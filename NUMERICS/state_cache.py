"""Lossless caches for the latest numerical run, with checksummed NPZ arrays.

States and source responses have separate commits, so an interrupted lookup
upgrade leaves equilibrium states reusable. An invalid entry emits a warning
and is recomputed by the caller. No object arrays or pickle are accepted.
"""

from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import tempfile
import warnings
import zipfile

import numpy as np

from settings import ALPHA_MAX, atomic_detuning, run_metadata


SCHEMA_VERSION = 2
DEFAULT_CACHE_DIR = Path(__file__).resolve().parent / "solved-ground-states"
WEB_DIRECTORY = "Gutzwiller_functional_phase_diagram_explorer"
_CHUNK = 262144


def _json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False,
                      default=lambda item: item.item() if isinstance(item, np.generic) else item)


def _digest(value):
    return hashlib.sha256(_json(value).encode("utf-8")).hexdigest()


def phase_metadata(accuracy, x_edges, mu_edges):
    """Record physical inputs, effective settings, grids, and solver identity."""
    metadata = dataset_metadata(accuracy, "phase")
    metadata.update({
        "grid": {"location": "cell_centres", "x_edges": x_edges.tolist(),
                 "mu_edges": mu_edges.tolist(),
                 "x": ((x_edges[:-1] + x_edges[1:]) / 2).tolist(),
                 "mu": ((mu_edges[:-1] + mu_edges[1:]) / 2).tolist()},
        "state_convention": "real, normalized, nonnegative; canonical number state in MI/vacuum",
    })
    return metadata


def dataset_metadata(accuracy, dataset, **overrides):
    """Identity shared by cached phase and auxiliary figure datasets."""
    root = Path(__file__).resolve().parent
    implementation = hashlib.sha256()
    for name in ("ground_state.py", "settings.py"):
        implementation.update(name.encode("utf-8"))
        implementation.update((root / name).read_bytes())
    metadata = {
        "schema_version": SCHEMA_VERSION,
        "solver": {"identity": "atomic-criterion-and-bisection/nonnegative-ground-state-v1",
                   "implementation_sha256": implementation.hexdigest(),
                   "numpy_version": np.__version__},
        "parameters": run_metadata(accuracy, []),
        "dataset": dataset, "overrides": overrides,
    }
    return json.loads(_json(metadata))


def response_metadata(metadata, alpha0):
    """The lookup range includes every computed fixed point and its vicinity."""
    return {**metadata, "source_response": {
        "alpha_min": 0., "alpha_max": max(ALPHA_MAX, 1.15 * float(np.max(alpha0))),
        "points": metadata["parameters"]["viewer_source_points"],
        "energy": "unshifted e0(alpha)=J*alpha^2+lambda_min(h(alpha))",
        "zero_source": "right limit m(0+)=sqrt(k+1)/2 at mu=J+k for nonnegative integer k; zero otherwise",
    }}


@dataclass
class PhaseRun:
    """Provenance of the exact archives read or committed during one preparation."""
    metadata: dict = field(default_factory=dict)
    checksums: dict = field(default_factory=dict)
    updated: bool = False


_phase_run = ContextVar("phase_run", default=None)


@contextmanager
def track_phase_run():
    """Collect validated phase records without reading the arrays a second time."""
    run = PhaseRun()
    token = _phase_run.set(run)
    try:
        yield run
    finally:
        _phase_run.reset(token)


def _track(record, *, saved=False):
    run = _phase_run.get()
    kind = record["kind"]
    if run is None or kind not in ("states", "responses"):
        return
    metadata = _phase_identity(record["metadata"])
    _require(not run.metadata or run.metadata == metadata, "Phase archives belong to different runs.")
    run.metadata = metadata
    run.checksums[kind] = record["sha256"]
    run.updated |= saved


def load_phase_run(cache_dir, accuracy):
    """Read a complete matching viewer run, returning None on any cache miss.

    This probe never computes, writes, or relies on the parameter-only summary.
    States and response arrays are both checked against their exact manifests.
    """
    if cache_dir is None:
        return None
    parameters = run_metadata(accuracy, [])
    rows, columns = accuracy.phase_grid
    metadata = phase_metadata(accuracy,
                              np.linspace(*parameters["phase_x_range"], columns + 1),
                              np.linspace(*parameters["phase_mu_range"], rows + 1))
    states = load(cache_dir, metadata, "states")
    if states is None:
        return None
    responses = load(cache_dir, response_metadata(metadata, states["alpha0"]), "responses")
    return None if responses is None else {**states, **responses}


def _paths(cache_dir, metadata, kind):
    if kind not in ("states", "responses", "density_contours", "horizontal_data", "response_data"):
        raise ValueError("Unknown cache entry kind.")
    directory = _run_directory(_cache_root(cache_dir), _phase_identity(metadata))
    stem = _entry_stem(metadata, kind)
    if kind == "responses":
        stem = _matching_response_stem(directory, stem, metadata)
    return directory / f"{stem}.npz", directory / f"{stem}.json"


def _cache_root(cache_dir):
    root = Path(cache_dir).absolute()
    _require(root.resolve() == root, "Cache root must not resolve through links.")
    _check_cache_path(root, root)
    return root


def _phase_identity(metadata):
    if not isinstance(metadata, dict):
        raise ValueError("Invalid cache run metadata.")
    return {key: value for key, value in metadata.items() if key != "source_response"}


def _number(value):
    return format(float(value), ".12g")


def _run_name(metadata):
    names = {"phase": "phase-diagram", "density_contours": "density-level-curves",
             "horizontal_data": "horizontal-observables", "response_data": "sample-response-curves"}
    name = names[metadata["dataset"]] + "-precision-" + _number(metadata["parameters"]["precision"])
    if metadata["dataset"] == "phase":
        rows, columns = metadata["parameters"]["phase_grid"]
        name += f"-grid-{rows}-by-{columns}"
    return name


def _stable_run_name(metadata):
    return {"phase": "phase-diagram", "density_contours": "density-level-curves",
            "horizontal_data": "horizontal-observables", "response_data": "sample-response-curves"}[metadata["dataset"]]


def _entry_stem(metadata, kind):
    if kind == "responses":
        return "source-response-curves"
    return {"states": "ground-states", "density_contours": "density-level-curves",
            "horizontal_data": "horizontal-observables", "response_data": "sample-response-curves"}[kind]


def _numbered_candidates(parent, base, *, suffix=""):
    pattern = re.compile(re.escape(base) + r"(?:-run-([2-9][0-9]*|1[0-9]+))?" + re.escape(suffix))
    if not parent.is_dir():
        return []
    candidates = []
    for path in parent.iterdir():
        match = pattern.fullmatch(path.name)
        if match:
            candidates.append((int(match[1] or 1), path))
    return [path for _, path in sorted(candidates)]


def _unused_name(parent, base, *, suffix="", reserved=()):
    number = 1
    while True:
        name = base if number == 1 else f"{base}-run-{number}"
        path = parent / (name + suffix)
        if not path.exists() and path not in reserved:
            return path
        number += 1


def _run_directory(root, metadata):
    base = _run_name(metadata)
    invalid = []
    candidates = [root / _stable_run_name(metadata), *_numbered_candidates(root, base)]
    for directory in candidates:
        _check_cache_path(root, directory)
        if not directory.is_dir():
            continue
        manifests = [directory / f"{_entry_stem(metadata, kind)}.json"
                     for kind in ("states", "density_contours", "horizontal_data", "response_data")]
        manifests += sorted(directory.glob("source-response-curves*.json"))
        for manifest in manifests:
            if not manifest.is_file():
                continue
            try:
                _check_cache_path(root, manifest)
                record = json.loads(manifest.read_text(encoding="utf-8"))
                if _phase_identity(record["metadata"]) == metadata:
                    return directory
            except (OSError, ValueError, KeyError, TypeError):
                invalid.append(manifest)
        if any(directory.glob("*.npz")) and not any(path.is_file() for path in manifests):
            invalid.append(directory)
    if invalid:
        warnings.warn(f"Unidentified or invalid cache metadata in {invalid[0]}; recomputing.",
                      RuntimeWarning, stacklevel=3)
    return root / _stable_run_name(metadata)


def _matching_response_stem(directory, base, metadata):
    invalid = []
    # Include orphan arrays when choosing the next unused name.
    candidates = {path.stem for suffix in (".json", ".npz")
                  for path in directory.glob(f"source-response-curves*{suffix}")}
    for stem in sorted(candidates):
        manifest = directory / f"{stem}.json"
        try:
            record = json.loads(manifest.read_text(encoding="utf-8"))
            if record["metadata"] == metadata:
                return stem
        except (OSError, ValueError, KeyError, TypeError):
            invalid.append(manifest)
    if invalid:
        warnings.warn(f"Invalid response cache metadata in {invalid[0]}; recomputing.",
                      RuntimeWarning, stacklevel=3)
    return base


def _legacy_paths(cache_dir, metadata, kind):
    directory = _cache_root(cache_dir) / _digest(_phase_identity(metadata))
    stem = f"responses-{_digest(metadata['source_response'])}" if kind == "responses" else kind
    return directory / f"{stem}.npz", directory / f"{stem}.json"


def _file_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024**2), b""):
            digest.update(block)
    return digest.hexdigest()


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _finite(value, *, nonnegative=False):
    # Bound validation workspace even for large source lookup arrays.
    flat = value.reshape(-1)
    for start in range(0, flat.size, _CHUNK):
        chunk = flat[start:start + _CHUNK]
        _require(np.all(np.isfinite(chunk)), "Nonfinite cached values.")
        if nonnegative:
            _require(np.all(chunk >= 0), "Negative cached nonnegative values.")


def _validate(data, metadata, kind):
    if kind not in ("states", "responses"):
        _validate_auxiliary(data, metadata, kind)
        return
    rows, columns = metadata["parameters"]["phase_grid"]
    shape = (rows, columns)
    cutoff = metadata["parameters"]["cutoff"]
    x, mu = np.meshgrid(metadata["grid"]["x"], metadata["grid"]["mu"])
    if kind == "states":
        expected = {name: shape for name in (
            "x", "mu", "alpha0", "rho0", "m0", "energy", "condensate_fraction")}
        expected["psi"] = shape + (cutoff + 1,)
    else:
        points = metadata["source_response"]["points"]
        expected = {"source_alpha": (points,), "source_m": shape + (points,),
                    "source_energy": shape + (points,)}
    _require(set(data) == set(expected), "Unexpected or missing cached arrays.")
    for name, target in expected.items():
        value = data[name]
        _require(value.shape == target and value.dtype == np.dtype("float64"),
                 f"Invalid shape or dtype for {name}.")
        if name != "condensate_fraction":
            _finite(value, nonnegative=name in ("psi", "alpha0", "rho0", "m0", "source_alpha", "source_m"))
    delta = atomic_detuning(x, mu)
    if kind == "responses":
        source = metadata["source_response"]
        np.testing.assert_array_equal(data["source_alpha"],
                                      np.linspace(source["alpha_min"], source["alpha_max"], points))
        degenerate = (delta >= 0) & (delta == np.floor(delta))
        endpoint = np.where(degenerate, np.sqrt(np.maximum(delta + 1, 0)) / 2, 0.)
        np.testing.assert_allclose(data["source_m"][..., 0], endpoint, atol=1e-12, rtol=1e-12)
        occupation = np.maximum(0, np.ceil(delta))
        atomic_energy = occupation * ((occupation - 1)/2 - delta)
        np.testing.assert_allclose(data["source_energy"][..., 0], atomic_energy,
                                   atol=1e-9, rtol=1e-10)
        return
    np.testing.assert_array_equal(data["x"], x)
    np.testing.assert_array_equal(data["mu"], mu)
    psi = data["psi"]
    probability = psi * psi
    n = np.arange(cutoff + 1)
    rho = np.sum(n * probability, axis=-1)
    m = np.sum(np.sqrt(n[1:]) * psi[..., :-1] * psi[..., 1:], axis=-1)
    np.testing.assert_allclose(probability.sum(axis=-1), 1., atol=2e-12, rtol=2e-12)
    np.testing.assert_allclose(data["rho0"], rho, atol=2e-11, rtol=2e-11)
    np.testing.assert_allclose(data["m0"], m, atol=2e-11, rtol=2e-11)
    alpha = data["alpha0"]
    tolerance = max(2e-9, 32 * metadata["parameters"]["tolerance"])
    np.testing.assert_allclose(m, alpha, atol=tolerance, rtol=tolerance)
    onsite = n * ((n - 1)/2 - delta[..., None])
    energy = np.sum(onsite * probability, axis=-1) + x * (alpha**2 - 2 * alpha * m)
    np.testing.assert_allclose(data["energy"], energy, atol=2e-9, rtol=2e-10)
    # A tridiagonal residual checks the state without diagonalizing.
    residual = (onsite - (data["energy"] - x * alpha**2)[..., None]) * psi
    coupling = (x * alpha)[..., None] * np.sqrt(n[1:])
    residual[..., :-1] -= coupling * psi[..., 1:]
    residual[..., 1:] -= coupling * psi[..., :-1]
    _require(np.max(np.abs(residual)) < 2e-9, "Cached state is not an eigenvector.")
    vacuum = rho == 0
    _require(np.array_equal(np.isnan(data["condensate_fraction"]), vacuum),
             "Condensate fraction must be NaN exactly in vacuum.")
    fraction = data["condensate_fraction"][~vacuum]
    _finite(fraction, nonnegative=True)
    np.testing.assert_allclose(fraction, alpha[~vacuum]**2 / rho[~vacuum], atol=2e-11, rtol=2e-11)
    zero = alpha == 0
    if np.any(zero):
        occupation = np.maximum(0, np.ceil(delta[zero])).astype(int)
        canonical = np.zeros((occupation.size, cutoff + 1))
        canonical[np.arange(occupation.size), occupation] = 1.
        np.testing.assert_array_equal(psi[zero], canonical)


def _validate_auxiliary(data, metadata, kind):
    parameters = metadata["parameters"]
    if kind == "density_contours":
        _require("levels" in data and data["levels"].ndim == 1
                 and "x" in data and data["x"].ndim == 1, "Invalid contour arrays.")
        expected = {"levels": data["levels"].shape, "offsets": (data["levels"].size + 1,),
                    "x": data["x"].shape, "mu": data["x"].shape}
    elif kind == "response_data":
        samples, points = len(parameters["sample_x"]), parameters["source_points"]
        expected = {"alpha": (points,), "m": (samples, points), "alpha0": (samples,),
                    "shifted_energy": (samples, points), "shifted_minimum": (samples,)}
    elif kind == "horizontal_data":
        _require("x" in data and data["x"].ndim == 1 and data["x"].size > 1,
                 "Invalid horizontal grid.")
        shape = data["x"].shape
        expected = {name: shape for name in (
            "x", "alpha0", "rho0", "condensate_fraction", "energy")}
        expected["critical"] = ()
    else:
        raise ValueError("Unknown auxiliary dataset.")
    _require(set(data) == set(expected), "Unexpected or missing cached arrays.")
    for name, shape in expected.items():
        _require(data[name].shape == shape and data[name].dtype == np.dtype("float64"),
                 f"Invalid shape or dtype for {name}.")
        _finite(data[name])
    if kind == "density_contours":
        levels, offsets = data["levels"], data["offsets"]
        candidates = np.asarray(parameters["density_levels"])
        _require(np.all(np.isin(levels, candidates)) and np.all(levels > 0)
                 and np.all(levels*4 == np.floor(levels*4)), "Invalid density levels.")
        _require(offsets[0] == 0 and offsets[-1] == data["x"].size
                 and np.all(offsets == np.floor(offsets)) and np.all(np.diff(offsets) >= 2),
                 "Invalid contour segment offsets.")
        lower, upper = parameters["phase_mu_range"]
        xmax = metadata["overrides"]["xmax"]
        _require(np.all((data["x"] >= 0) & (data["x"] <= xmax))
                 and np.all((data["mu"] >= lower) & (data["mu"] <= upper)),
                 "Cached contours leave the phase window.")
        offsets = offsets.astype(int)
        for a, b in zip(offsets[:-1], offsets[1:]):
            _require(np.all(np.diff(data["x"][a:b]) > 0), "Invalid contour grids.")
    elif kind == "response_data":
        np.testing.assert_array_equal(data["alpha"],
                                      np.linspace(0, parameters["source_alpha_range"][1], points))
        np.testing.assert_allclose(data["shifted_energy"][:, 0], 0., atol=1e-12)
        _require(np.all(data["m"] >= 0) and np.all(data["alpha0"] >= 0),
                 "Negative source responses.")
    else:
        _require(data["x"][0] == 0 and np.all(np.diff(data["x"]) > 0),
                 "Invalid horizontal grid.")
        np.testing.assert_allclose([data["alpha0"][0], data["rho0"][0],
                                    data["condensate_fraction"][0], data["energy"][0]],
                                   [0., 1., 0., -.5], atol=1e-12)
        _require(np.all(data["rho0"] > 0) and np.all(data["alpha0"] >= 0),
                 "Invalid horizontal observables.")
        np.testing.assert_allclose(data["condensate_fraction"],
                                   data["alpha0"]**2 / data["rho0"], atol=2e-11, rtol=2e-11)


def load(cache_dir, metadata, kind):
    """Return a validated entry, or None on a cold miss or warned invalid entry."""
    arrays_path, metadata_path = _paths(cache_dir, metadata, kind)
    if not arrays_path.exists() and not metadata_path.exists():
        # Existing hash-named caches remain readable until explicitly migrated.
        arrays_path, metadata_path = _legacy_paths(cache_dir, metadata, kind)
        if not arrays_path.exists() and not metadata_path.exists():
            return None
    _check_cache_path(_cache_root(cache_dir), arrays_path)
    _check_cache_path(_cache_root(cache_dir), metadata_path)
    try:
        record = json.loads(metadata_path.read_text(encoding="utf-8"))
        _require(isinstance(record, dict), "Invalid cache manifest.")
        if isinstance(record.get("metadata"), dict) and record["metadata"] != metadata:
            return None
        data = _read_entry(arrays_path, metadata_path, metadata, kind, record=record)
        _track(record)
        return data
    except (OSError, ValueError, KeyError, TypeError, OverflowError, EOFError,
            AssertionError, zipfile.BadZipFile) as error:
        warnings.warn(f"Ignoring invalid {kind} cache {arrays_path}: {error}; recomputing.",
                      RuntimeWarning, stacklevel=2)
        return None


def _read_entry(arrays_path, metadata_path, metadata, kind, *, record=None):
    if record is None:
        record = json.loads(metadata_path.read_text(encoding="utf-8"))
    _require(record["metadata"] == metadata and record["kind"] == kind,
             "Cache identity does not match the requested settings.")
    _require(_file_digest(arrays_path) == record["sha256"], "Cache checksum mismatch.")
    with np.load(arrays_path, allow_pickle=False) as archive:
        data = {name: archive[name] for name in archive.files}
    _validate(data, metadata, kind)
    _require(record["arrays"] == _array_metadata(data), "Cache array manifest mismatch.")
    return data


def _array_metadata(data):
    return {name: {"shape": list(value.shape), "dtype": str(value.dtype)}
            for name, value in data.items()}


def record_last_run(cache_dir, metadata, response_metadata=None):
    """Atomically register only compact parameter values for the last phase run."""
    root = _cache_root(cache_dir)
    _atomic_json(_check_cache_path(root, root / "last_run.json"),
                 last_run_parameters(metadata, response_metadata))


def _sequence_parameters(values):
    values = np.asarray(values, dtype=float)
    count = values.size
    if count == 0:
        return {"count": 0}
    start, end = float(values[0]), float(values[-1])
    if count == 1 or np.allclose(values, np.linspace(start, end, count), rtol=2e-14, atol=2e-15):
        return {"start": start, "end": end, "step": (end-start)/(count-1) if count > 1 else 0.,
                "count": count}
    return {"count": count, **{f"point_{i}": float(value) for i, value in enumerate(values, 1)}}


def last_run_parameters(metadata, response_metadata=None):
    """Scalar controls and compact grid descriptions, without identity or prose."""
    parameters = _run_identity(metadata)["parameters"]
    result = {name: value for name, value in parameters.items()
              if isinstance(value, (int, float, bool)) or value is None}
    rows, columns = parameters["phase_grid"]
    result["phase_grid"] = {"mu_cells": rows, "x_cells": columns}
    grid = metadata.get("grid")
    if grid is None:
        x_edges = np.linspace(*parameters["phase_x_range"], columns + 1)
        mu_edges = np.linspace(*parameters["phase_mu_range"], rows + 1)
        grid = {"x_edges": x_edges, "mu_edges": mu_edges,
                "x": (x_edges[:-1] + x_edges[1:]) / 2,
                "mu": (mu_edges[:-1] + mu_edges[1:]) / 2}
    result["grids"] = {name: _sequence_parameters(grid[name])
                       for name in ("x_edges", "mu_edges", "x", "mu")}
    for name in ("phase_x_range", "phase_mu_range", "horizontal_x_range"):
        result[name] = {"start": parameters[name][0], "end": parameters[name][1]}
    for name in ("density_levels", "sample_x"):
        result[name] = _sequence_parameters(parameters[name])
    if metadata.get("overrides"):
        result["overrides"] = {name: value for name, value in metadata["overrides"].items()
                               if isinstance(value, (int, float, bool)) or value is None}
    result["source_alpha"] = _sequence_parameters(
        np.linspace(*parameters["source_alpha_range"], parameters["source_points"]))
    if response_metadata is not None:
        source = response_metadata["source_response"]
        result["viewer_source_alpha"] = _sequence_parameters(
            np.linspace(source["alpha_min"], source["alpha_max"], source["points"]))
    return result


def _atomic_json(path, record):
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix=".json", mode="w",
                                         encoding="utf-8", delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(json.dumps(record, indent=2, sort_keys=True, allow_nan=False) + "\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def save(cache_dir, metadata, kind, data):
    """Stage a validated dataset, then replace only managed data from older runs."""
    data = {name: np.asarray(value, dtype=np.float64) for name, value in data.items()}
    _validate(data, metadata, kind)
    root = _cache_root(cache_dir)
    root.mkdir(parents=True, exist_ok=True)
    entries = _managed_entries(root)
    identity = _run_identity(metadata)
    retained = [entry for entry in entries if _run_identity(entry["metadata"]) == identity
                and entry["kind"] != kind]
    if kind == "states":
        retained = [entry for entry in retained if entry["kind"] != "responses"
                    or _phase_identity(entry["metadata"]) == _phase_identity(metadata)]
    directory = root / _stable_run_name(metadata)
    stem = _entry_stem(metadata, kind)
    arrays_path, metadata_path = directory / f"{stem}.npz", directory / f"{stem}.json"
    known = {root / entry[name] for entry in entries for name in ("arrays", "manifest")}
    for target in (arrays_path, metadata_path):
        _check_cache_path(root, target)
        _require(not target.exists() or target in known, f"Refusing to overwrite unmanaged file: {target}")
    new_entry = {"kind": kind, "metadata": metadata, "arrays": arrays_path.relative_to(root).as_posix(),
                 "manifest": metadata_path.relative_to(root).as_posix()}
    obsolete = [entry for entry in entries if entry not in retained]
    stage = Path(tempfile.mkdtemp(prefix="pending-save-", dir=root))
    _check_cache_path(root, stage)
    staged_files = []
    backups = []
    published = []
    complete = False
    made_directory = not directory.exists()
    try:
        arrays_temp = stage / "new-arrays.npz"
        staged_files.append(arrays_temp)
        with arrays_temp.open("wb") as stream:
            np.savez_compressed(stream, **data)
            stream.flush()
            os.fsync(stream.fileno())
        record = {"metadata": metadata, "kind": kind, "sha256": _file_digest(arrays_temp),
                  "arrays": _array_metadata(data)}
        metadata_temp = stage / "new-arrays.json"
        staged_files.append(metadata_temp)
        _atomic_json(metadata_temp, record)
        _read_entry(arrays_temp, metadata_temp, metadata, kind)
        inventory = stage / "new-cache-manifest.json"
        staged_files.append(inventory)
        _atomic_json(inventory, {"format": "latest-numerical-cache", "version": 1,
                                 "entries": retained + [new_entry]})
        replacements = [(arrays_temp, arrays_path), (metadata_temp, metadata_path),
                        (inventory, root / "cache-manifest.json")]
        if not retained or not any(_run_identity(entry["metadata"]) == identity for entry in entries):
            summary = stage / "new-last-run.json"
            staged_files.append(summary)
            _atomic_json(summary, last_run_parameters(metadata, metadata if kind == "responses" else None))
            replacements.append((summary, root / "last_run.json"))
        retired = {root / entry[name] for entry in obsolete for name in ("arrays", "manifest")}
        retired.update(target for _, target in replacements)
        for number, original in enumerate(sorted(retired)):
            _check_cache_path(root, original)
            if original.exists():
                backup = stage / f"previous-{number}-{original.name}"
                staged_files.append(backup)
                os.replace(original, backup)
                backups.append((backup, original))
        directory.mkdir(parents=True, exist_ok=True)
        for source, target in replacements:
            _check_cache_path(root, target)
            os.replace(source, target)
            published.append(target)
        complete = True
    except BaseException:
        try:
            for target in reversed(published):
                _remove_managed_file(root, target)
            for backup, original in reversed(backups):
                os.replace(backup, original)
            complete = True
        except OSError as rollback_error:
            raise RuntimeError(f"Cache rollback could not finish; previous files are preserved in {stage}") from rollback_error
        raise
    finally:
        if complete or not backups:
            for path in staged_files:
                if path.exists():
                    _remove_managed_file(root, path)
            _remove_empty_directory(root, stage)
        if made_directory and directory.is_dir() and not any(directory.iterdir()):
            _remove_empty_directory(root, directory)
    _track(record, saved=True)
    for old_directory in {root / entry["arrays"] for entry in obsolete}:
        old_directory = old_directory.parent
        _check_cache_path(root, old_directory)
        if old_directory.is_dir() and not any(old_directory.iterdir()):
            _remove_empty_directory(root, old_directory)


def _run_identity(metadata):
    parameters = dict(metadata["parameters"])
    if "grid" in metadata:
        grid = metadata["grid"]
        parameters["phase_x_range"] = [grid["x_edges"][0], grid["x_edges"][-1]]
        parameters["phase_mu_range"] = [grid["mu_edges"][0], grid["mu_edges"][-1]]
    parameters["contour_xmax"] = metadata.get("overrides", {}).get("xmax", parameters["phase_x_range"][1])
    parameters["cutoff"] = metadata.get("overrides", {}).get("cutoff", parameters["cutoff"])
    return {"parameters": parameters, "solver": metadata["solver"], "schema_version": metadata["schema_version"]}


def _managed_entry(root, entry):
    kind, metadata = entry["kind"], entry["metadata"]
    _require(kind in ("states", "responses", "density_contours", "horizontal_data", "response_data")
             and isinstance(metadata, dict) and "parameters" in metadata and "solver" in metadata,
             "Invalid managed cache identity.")
    arrays, manifest = Path(entry["arrays"]), Path(entry["manifest"])
    _require(len(arrays.parts) == 2 and arrays.with_suffix(".json") == manifest,
             "Invalid managed cache paths.")
    allowed_directory = (re.fullmatch(r"[0-9a-f]{64}", arrays.parts[0]) or re.fullmatch(
        r"(?:phase-diagram|density-level-curves|horizontal-observables|sample-response-curves)"
        r"(?:-precision-[0-9.e+\-]+(?:-grid-[0-9]+-by-[0-9]+)?)?(?:-run-[0-9]+)?", arrays.parts[0]))
    allowed_stem = {"states": r"(?:ground-states|states)",
                    "responses": r"(?:source-response-curves(?:-[0-9]+-points)?(?:-run-[0-9]+)?|responses-[0-9a-f]{64})",
                    "density_contours": r"(?:density-level-curves|density_contours)",
                    "horizontal_data": r"(?:horizontal-observables|horizontal_data)",
                    "response_data": r"(?:sample-response-curves|response_data)"}[kind]
    _require(allowed_directory and arrays.suffix == ".npz" and re.fullmatch(allowed_stem, arrays.stem),
             "Unrecognized managed cache paths.")
    _check_cache_path(root, root / arrays)
    _check_cache_path(root, root / manifest)
    return entry


def _managed_entries(root):
    registry = root / "cache-manifest.json"
    entries = {}
    if registry.exists():
        _check_cache_path(root, registry)
        record = json.loads(registry.read_text(encoding="utf-8"))
        _require(record.get("format") == "latest-numerical-cache" and record.get("version") == 1,
                 "Refusing to overwrite an unrecognized cache-manifest.json.")
        for entry in record["entries"]:
            _managed_entry(root, entry)
            entries[entry["arrays"]] = entry
    # Recognize earlier cache layouts without rewriting them on a cache hit.
    for directory in root.iterdir():
        if not directory.is_dir() or directory.is_symlink():
            continue
        attributes = getattr(directory.lstat(), "st_file_attributes", 0)
        if attributes & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0):
            continue
        for manifest in directory.glob("*.json"):
            try:
                _check_cache_path(root, manifest)
                record = json.loads(manifest.read_text(encoding="utf-8"))
                entry = {"kind": record["kind"], "metadata": record["metadata"],
                         "arrays": manifest.with_suffix(".npz").relative_to(root).as_posix(),
                         "manifest": manifest.relative_to(root).as_posix()}
                if not re.fullmatch(r"[0-9a-f]{64}", record["sha256"]):
                    continue
                _managed_entry(root, entry)
            except (OSError, ValueError, KeyError, TypeError):
                continue
            entries[entry["arrays"]] = entry
    return list(entries.values())


def _remove_managed_file(root, path):
    _check_cache_path(root, path)
    _require(path.name != "AGENTS.md", "Protected instruction files must never be removed.")
    try:
        path.unlink(missing_ok=True)
    except PermissionError:
        if not (getattr(path.lstat(), "st_file_attributes", 0) & getattr(stat, "FILE_ATTRIBUTE_READONLY", 0)):
            raise
        path.chmod(stat.S_IWRITE)
        path.unlink()


def _check_cache_path(root, path):
    """Reject links/reparse points and paths outside this exact cache root."""
    path = Path(path)
    _require(path.absolute().is_relative_to(root), f"Path is outside the cache root: {path}")
    for candidate in (root, *reversed(path.parents), path):
        if not candidate.absolute().is_relative_to(root):
            continue
        if candidate.exists() or candidate.is_symlink():
            attributes = getattr(candidate.lstat(), "st_file_attributes", 0)
            _require(not candidate.is_symlink()
                     and not (attributes & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0)),
                     f"Links and junctions are not allowed in cache migration: {candidate}")
    _require(path.resolve().is_relative_to(root), f"Resolved path is outside the cache root: {path}")
    return path


def _inspect_cache_tree(root):
    pending = [root]
    while pending:
        for path in pending.pop().iterdir():
            _check_cache_path(root, path)
            if path.is_dir():
                pending.append(path)


def _remove_empty_directory(root, directory):
    _check_cache_path(root, directory)
    _require(not any(directory.iterdir()), f"Cannot remove nonempty legacy directory: {directory}")
    try:
        directory.rmdir()
    except PermissionError:
        # Synced Windows directories can retain the read-only attribute after
        # their contents have moved. Change only this verified empty directory.
        attributes = getattr(directory.lstat(), "st_file_attributes", 0)
        if not (attributes & getattr(stat, "FILE_ATTRIBUTE_READONLY", 0)):
            raise
        directory.chmod(stat.S_IWRITE)
        directory.rmdir()


def migrate_legacy_cache(cache_dir, *, dry_run=False):
    """Move validated legacy entries to readable names without rewriting arrays.

    The full tree, every checksum and each destination are checked before any
    move. Existing readable directories are retained; collisions use run-2,
    run-3, etc. The returned plan records the original and resulting paths.
    """
    supplied = Path(cache_dir).absolute()
    root = supplied.resolve(strict=True)
    _require(root == supplied and root.is_dir(), "Cache root must be a real directory without links.")
    _check_cache_path(root, root)
    _inspect_cache_tree(root)
    reserved = set()
    plan = []
    for directory in sorted(root.iterdir()):
        if not directory.is_dir() or not re.fullmatch(r"[0-9a-f]{64}", directory.name):
            continue
        if not any(directory.iterdir()):
            plan.append({"from": directory.name, "to": None, "files": []})
            continue
        records = []
        expected_files = set()
        for manifest in sorted(directory.glob("*.json")):
            record = json.loads(manifest.read_text(encoding="utf-8"))
            metadata, kind = record["metadata"], record["kind"]
            arrays, expected_manifest = _legacy_paths(root, metadata, kind)
            _require(manifest == expected_manifest, f"Unexpected legacy manifest path: {manifest}")
            _read_entry(arrays, manifest, metadata, kind)
            expected_files.update((arrays, manifest))
            records.append((metadata, kind, arrays, manifest, record["sha256"]))
        _require(bool(records) and set(directory.iterdir()) == expected_files,
                 f"Unregistered files in legacy directory: {directory}")
        identity = _phase_identity(records[0][0])
        _require(all(_phase_identity(item[0]) == identity for item in records),
                 f"Mixed run identities in {directory}")
        destination = _unused_name(root, _run_name(identity), reserved=reserved)
        reserved.add(destination)
        _check_cache_path(root, destination)
        files = []
        stems = set()
        for metadata, kind, arrays, manifest, checksum in records:
            base = _entry_stem(metadata, kind)
            stem, number = base, 1
            while stem in stems:
                number += 1
                stem = f"{base}-run-{number}"
            stems.add(stem)
            for source, suffix in ((arrays, ".npz"), (manifest, ".json")):
                target = _check_cache_path(root, destination / (stem + suffix))
                _require(not target.exists(), f"Migration destination already exists: {target}")
                files.append({"from": str(source.relative_to(root)), "to": str(target.relative_to(root)),
                              "sha256": checksum if suffix == ".npz" else _file_digest(source)})
        plan.append({"from": directory.name, "to": destination.name, "files": files})
    last = root / "last_run.json"
    compact_last = None
    if last.is_file():
        previous = json.loads(last.read_text(encoding="utf-8"))
        if "metadata" in previous:
            response = None
            if previous.get("response_manifest") is not None:
                response_manifest = _check_cache_path(root, root / previous["response_manifest"])
                response = json.loads(response_manifest.read_text(encoding="utf-8"))["metadata"]
            compact_last = last_run_parameters(previous["metadata"], response)
    report = {"directories": plan, "last_run_updated": compact_last is not None, "dry_run": dry_run}
    if dry_run:
        return report
    for group in plan:
        if not group["files"]:
            _remove_empty_directory(root, root / group["from"])
            continue
        destination = _check_cache_path(root, root / group["to"])
        destination.mkdir(exist_ok=False)
        for item in group["files"]:
            source = _check_cache_path(root, root / item["from"])
            target = _check_cache_path(root, root / item["to"])
            _require(not target.exists(), f"Migration destination already exists: {target}")
            source.rename(target)
            _require(_file_digest(target) == item["sha256"], f"Migration checksum mismatch: {target}")
        source_directory = _check_cache_path(root, root / group["from"])
        _remove_empty_directory(root, source_directory)
    if compact_last is not None:
        _atomic_json(last, compact_last)
    return report


def _check_web_folder(target):
    """Refuse to replace anything except the generated grid and numbered tiles."""
    _inspect_cache_tree(target)
    grid, tiles = target / "grid.js", target / "tiles"
    _require(not (set(target.iterdir()) - {grid, tiles}), f"Unexpected files in {target}")
    _require(not grid.exists() or grid.is_file(), f"Unexpected grid path: {grid}")
    if tiles.exists():
        _require(tiles.is_dir() and all(p.is_file() and re.fullmatch(r"[0-9]+\.js", p.name)
                                        for p in tiles.iterdir()), f"Unexpected files in {tiles}")


@contextmanager
def staged_web_export(parent):
    """Publish a complete folder, restoring the old one if the final rename fails."""
    root = _cache_root(parent)
    target = _check_cache_path(root, root / WEB_DIRECTORY)
    with tempfile.TemporaryDirectory(prefix=".phase-export-", dir=root) as temp:
        new = Path(temp) / "new"
        new.mkdir()
        yield new

        previous = None
        if target.exists():
            _check_web_folder(target)
            # Outside the temporary folder so even a failed rollback keeps the backup.
            previous = Path(temp + "-previous")
            target.rename(previous)
        try:
            new.rename(target)
        except BaseException:
            if previous is not None:
                previous.rename(target)
            raise
        if previous is not None:
            shutil.rmtree(previous)
