"""Tiny deterministic cache checks; temporary output stays inside the project.

From NUMERICS: python -B -m unittest discover -s tests -v.
No production grids, figures, or random samples are generated.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import stat
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import numpy as np

import ground_state as gs
from settings import Accuracy
import state_cache


class TinyAccuracy(Accuracy):
    cutoff = property(lambda self: 8)
    tolerance = property(lambda self: 1e-7)
    phase_grid = property(lambda self: (5, 4))
    viewer_source_points = property(lambda self: 7)
    source_points = property(lambda self: 9)
    contour_points = property(lambda self: 2)
    horizontal_points = property(lambda self: 6)
    onset_points = property(lambda self: 2)


class StateCacheTests(unittest.TestCase):
    accuracy = TinyAccuracy(.1)

    def setUp(self):
        numerics = Path(__file__).resolve().parents[1]
        research_root = numerics.parents[1]
        working = research_root / "AGENTS"
        if not ((research_root / "AGENTS.md").is_file() and working.is_dir()
                and working.resolve().is_relative_to(research_root)):
            working = numerics
        working = working.resolve(strict=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="state-cache-check-", dir=working)
        self.cache = Path(self.temporary.name).resolve(strict=True)
        # Verify the target before TemporaryDirectory's recursive cleanup.
        self.assertEqual(self.cache.parent, working)
        self.addCleanup(self.temporary.cleanup)

    def phase(self, **kwargs):
        return gs.phase_data(accuracy=self.accuracy, cache_dir=self.cache, **kwargs)

    def test_temporary_directory_falls_back_inside_standalone_clone(self):
        clone = self.cache / "clone" / "NUMERICS"
        (clone / "tests").mkdir(parents=True)
        # An unrelated neighbouring AGENTS directory must not attract writes.
        (self.cache / "AGENTS").mkdir()
        probe = StateCacheTests()
        try:
            with patch(f"{__name__}.__file__", str(clone / "tests" / "test_state_cache.py")):
                probe.setUp()
            self.assertEqual(probe.cache.parent, clone.resolve())
        finally:
            probe.doCleanups()

    def assert_data_equal(self, first, second):
        self.assertEqual(set(first), set(second))
        for name in first:
            np.testing.assert_array_equal(first[name], second[name], err_msg=name)

    def reseal(self, arrays_path, manifest_path, data):
        np.savez_compressed(arrays_path, **data)
        record = json.loads(manifest_path.read_text(encoding="utf-8"))
        record["sha256"] = hashlib.sha256(arrays_path.read_bytes()).hexdigest()
        manifest_path.write_text(json.dumps(record), encoding="utf-8")

    def make_legacy_cache(self):
        """Recreate the earlier layout by renaming fixtures, without changing NPZ bytes."""
        phase, response = None, None
        (self.cache / "cache-manifest.json").unlink(missing_ok=True)
        for directory in list(self.cache.iterdir()):
            if not directory.is_dir():
                continue
            records = [(path.stem, json.loads(path.read_text(encoding="utf-8")))
                       for path in directory.glob("*.json")]
            identity = state_cache._phase_identity(records[0][1]["metadata"])
            legacy = self.cache / state_cache._digest(identity)
            legacy.mkdir()
            for original, record in records:
                arrays, manifest = state_cache._legacy_paths(self.cache, record["metadata"], record["kind"])
                (directory / f"{original}.npz").rename(arrays)
                (directory / f"{original}.json").rename(manifest)
                if record["kind"] == "states":
                    phase = record["metadata"]
                elif record["kind"] == "responses":
                    response = record["metadata"]
            state_cache._remove_empty_directory(self.cache, directory)
        if phase is not None:
            _, manifest = state_cache._legacy_paths(self.cache, phase, "states")
            previous = {"metadata": phase, "state_manifest": str(manifest.relative_to(self.cache)),
                        "response_manifest": None}
            if response is not None:
                _, manifest = state_cache._legacy_paths(self.cache, response, "responses")
                previous["response_manifest"] = str(manifest.relative_to(self.cache))
            (self.cache / "last_run.json").write_text(json.dumps(previous), encoding="utf-8")
        return phase, response

    def test_stable_names_replace_solver_and_response_versions(self):
        data = self.phase(include_responses=True)
        directory = self.cache / "phase-diagram"
        self.assertTrue((directory / "ground-states.npz").is_file())
        self.assertTrue((directory / "source-response-curves.npz").is_file())
        record = json.loads((directory / "ground-states.json").read_text(encoding="utf-8"))
        metadata = record["metadata"]
        other = {**metadata, "solver": {**metadata["solver"], "identity": "different test solver"}}
        states = {name: value for name, value in data.items() if not name.startswith("source_")}
        state_cache.save(self.cache, other, "states", states)
        self.assertEqual(len(list(self.cache.glob("*/ground-states.json"))), 1)
        self.assertFalse(list(self.cache.glob("*/source-response-curves*.npz")))
        with patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")):
            self.assertIsNone(state_cache.load(self.cache, metadata, "states"))
            self.assert_data_equal(states, state_cache.load(self.cache, other, "states"))
        response = state_cache.response_metadata(other, data["alpha0"])
        revised = {**response, "source_response": {**response["source_response"],
                    "alpha_max": response["source_response"]["alpha_max"] + .25}}
        lookup = {name: value for name, value in data.items() if name.startswith("source_")}
        state_cache.save(self.cache, response, "responses", lookup)
        other_lookup = gs._phase_responses(data["x"], data["mu"], revised["source_response"]["alpha_max"],
                                           accuracy=self.accuracy, progress=False)
        state_cache.save(self.cache, revised, "responses", other_lookup)
        self.assertEqual(len(list(directory.glob("source-response-curves*.json"))), 1)
        self.assert_data_equal(other_lookup, state_cache.load(self.cache, revised, "responses"))
        self.assertIsNone(state_cache.load(self.cache, response, "responses"))
        self.assert_data_equal(states, state_cache.load(self.cache, other, "states"))
        for path in self.cache.rglob("*"):
            self.assertIsNone(re.search(r"[0-9a-f]{64}", path.name))
            self.assertNotIn("-run-", path.name)
        inventory = json.loads((self.cache / "cache-manifest.json").read_text(encoding="utf-8"))
        for entry in inventory["entries"]:
            self.assertNotIn("\\", entry["arrays"])
            self.assertNotIn("\\", entry["manifest"])

    def test_migration_preserves_every_dataset_and_exact_cache_hits(self):
        phase = self.phase(include_responses=True)
        contour = gs.density_contours(accuracy=self.accuracy, cache_dir=self.cache)
        horizontal = gs.horizontal_data(accuracy=self.accuracy, cache_dir=self.cache)
        response = gs.response_data(accuracy=self.accuracy, cache_dir=self.cache)
        self.make_legacy_cache()
        previous = (self.cache / "last_run.json").read_bytes()
        if os.name == "nt":
            for directory in self.cache.iterdir():
                if directory.is_dir():
                    directory.chmod(stat.S_IREAD)
        before = {path: (hashlib.sha256(path.read_bytes()).hexdigest(), path.stat().st_mtime_ns)
                  for path in self.cache.glob("*/*.npz")}
        with patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")), \
                patch.object(gs, "ground_state", side_effect=AssertionError("solver called")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("diagonalization called")):
            # Legacy layout is still readable before migration.
            self.assert_data_equal(phase, self.phase(include_responses=True))
            # Restore the previous full-metadata last-run fixture for migration.
            (self.cache / "last_run.json").write_bytes(previous)
            dry = state_cache.migrate_legacy_cache(self.cache, dry_run=True)
            self.assertEqual(len(dry["directories"]), 4)
            self.assertTrue(all(path.exists() for path in before))
            report = state_cache.migrate_legacy_cache(self.cache)
            self.assertTrue(report["last_run_updated"])
            for group in report["directories"]:
                for item in group["files"]:
                    if item["from"].endswith(".npz"):
                        target = self.cache / item["to"]
                        checksum, modified = before[self.cache / item["from"]]
                        self.assertEqual(hashlib.sha256(target.read_bytes()).hexdigest(), checksum)
                        self.assertEqual(target.stat().st_mtime_ns, modified)
            self.assert_data_equal(phase, self.phase(include_responses=True))
            self.assert_data_equal(horizontal, gs.horizontal_data(accuracy=self.accuracy, cache_dir=self.cache))
            self.assert_data_equal(response, gs.response_data(accuracy=self.accuracy, cache_dir=self.cache))
            repeated = gs.density_contours(accuracy=self.accuracy, cache_dir=self.cache)
            for first, second in zip(contour, repeated):
                for a, b in zip(first, second):
                    np.testing.assert_array_equal(a, b)
        self.assertFalse(any(re.fullmatch(r"[0-9a-f]{64}", path.name)
                             for path in self.cache.iterdir()))
        summary = json.loads((self.cache / "last_run.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["precision"], self.accuracy.precision)
        self.assertNotIn("metadata", summary)
        self.assertEqual(state_cache.migrate_legacy_cache(self.cache)["directories"], [])

    def test_migration_never_overwrites_unrelated_readable_directory(self):
        expected = self.phase()
        self.make_legacy_cache()
        occupied = self.cache / "phase-diagram-precision-0.1-grid-5-by-4"
        occupied.mkdir()
        marker = occupied / "unrelated.txt"
        marker.write_text("preserve this", encoding="utf-8")
        report = state_cache.migrate_legacy_cache(self.cache)
        self.assertEqual(report["directories"][0]["to"], occupied.name + "-run-2")
        self.assertEqual(marker.read_text(encoding="utf-8"), "preserve this")
        with patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")):
            self.assert_data_equal(expected, self.phase())

    def test_migration_preflight_rejects_corruption_without_moves(self):
        self.phase(include_responses=True)
        self.make_legacy_cache()
        bad = next(self.cache.glob("*/responses-*.npz"))
        bad.write_bytes(b"corrupt")
        before = {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()}
        with self.assertRaisesRegex(ValueError, "checksum mismatch"):
            state_cache.migrate_legacy_cache(self.cache)
        self.assertEqual(before, {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()})

    def test_migration_cleans_empty_legacy_directory_after_interruption(self):
        empty = self.cache / ("0" * 64)
        empty.mkdir()
        if os.name == "nt":
            empty.chmod(stat.S_IREAD)
        report = state_cache.migrate_legacy_cache(self.cache)
        self.assertEqual(report["directories"], [{"from": empty.name, "to": None, "files": []}])
        self.assertFalse(empty.exists())

    def test_migration_rejects_symbolic_links(self):
        self.phase()
        self.make_legacy_cache()
        target = self.cache / "target"
        target.mkdir()
        link = self.cache / "linked"
        try:
            os.symlink(target, link, target_is_directory=True)
        except (OSError, NotImplementedError) as error:
            self.skipTest(f"Symbolic link creation is unavailable: {error}")
        try:
            with self.assertRaisesRegex(ValueError, "Links and junctions"):
                state_cache.migrate_legacy_cache(self.cache)
        finally:
            link.unlink()

    def test_migration_rejects_windows_reparse_attributes(self):
        marked = self.cache / "junction"
        marked.mkdir()
        original = Path.lstat

        def attributes(path, *args, **kwargs):
            result = original(path, *args, **kwargs)
            if path == marked:
                return SimpleNamespace(st_mode=result.st_mode,
                    st_file_attributes=getattr(result, "st_file_attributes", 0)
                    | getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 1024))
            return result

        with patch.object(Path, "lstat", attributes), \
                self.assertRaisesRegex(ValueError, "Links and junctions"):
            state_cache.migrate_legacy_cache(self.cache)

    def test_migration_rejects_last_run_path_outside_exact_cache_root(self):
        self.phase()
        self.make_legacy_cache()
        last = self.cache / "last_run.json"
        record = json.loads(last.read_text(encoding="utf-8"))
        record["response_manifest"] = "../outside.json"
        last.write_text(json.dumps(record), encoding="utf-8")
        before = {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()}
        with self.assertRaisesRegex(ValueError, "outside the cache root"):
            state_cache.migrate_legacy_cache(self.cache)
        self.assertEqual(before, {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()})

    @patch.multiple(gs, XMAX=.325, MUMIN=-.4, MUMAX=3.)
    def test_states_match_direct_solver_and_are_lossless_on_hit(self):
        data = self.phase()
        self.assertEqual(data["psi"].shape, (5, 4, 9))
        self.assertTrue(np.all(data["psi"] >= 0))
        np.testing.assert_allclose(np.sum(data["psi"]**2, axis=-1), 1., atol=1e-14)
        eigenvalue, psi = gs.ground_state(data["x"], data["mu"], data["alpha0"],
                                         accuracy=self.accuracy)
        np.testing.assert_allclose(data["psi"], psi, atol=2e-13)
        np.testing.assert_allclose(data["energy"], data["x"] * data["alpha0"]**2 + eigenvalue, atol=2e-12)
        m, rho = gs._observables(psi)
        np.testing.assert_allclose(data["m0"], m, atol=1e-14)
        np.testing.assert_allclose(data["rho0"], rho, atol=1e-14)
        self.assertTrue(np.any(rho == 0))
        self.assertTrue(np.any((rho > 0) & (data["alpha0"] == 0)))
        np.testing.assert_array_equal(np.isnan(data["condensate_fraction"]), rho == 0)
        with patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")), \
                patch.object(gs, "ground_state", side_effect=AssertionError("solver called")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("diagonalization called")):
            self.assert_data_equal(data, self.phase())
        record = json.loads(next(self.cache.glob("*/ground-states.json")).read_text(encoding="utf-8"))
        metadata = record["metadata"]
        self.assertEqual(metadata["parameters"]["cutoff"], self.accuracy.cutoff)
        self.assertEqual(metadata["parameters"]["precision"], self.accuracy.precision)
        self.assertEqual(metadata["parameters"]["phase_grid"], [5, 4])
        self.assertEqual(len(metadata["grid"]["x_edges"]), 5)
        self.assertIn("implementation_sha256", metadata["solver"])
        with np.load(next(self.cache.glob("*/ground-states.npz")), allow_pickle=False) as archive:
            self.assertEqual(archive["psi"].dtype, np.dtype("float64"))

    def test_equilibrium_optional_state_uses_one_final_solve(self):
        x = np.array([.02, .02, .25])
        mu = np.array([-.5, 1.5, .5])
        original = gs.ground_state
        with patch.object(gs, "ground_state", wraps=original) as solver:
            plain = gs.equilibrium(x, mu, accuracy=self.accuracy)
            calls = solver.call_count
        with patch.object(gs, "ground_state", wraps=original) as solver:
            result = gs.equilibrium(x, mu, accuracy=self.accuracy, return_state=True)
            self.assertEqual(solver.call_count, calls)
        for expected, actual in zip(plain, result[:3]):
            np.testing.assert_array_equal(expected, actual)
        np.testing.assert_array_equal(result[3][0], np.eye(9)[0])
        np.testing.assert_array_equal(result[3][1], np.eye(9)[2])
        self.assertGreater(float(result[0][2]), 0.)

    def test_changed_accuracy_and_grid_replace_previous_run(self):
        first = self.phase(include_responses=True)
        marker = self.cache / "phase-diagram" / "notes.txt"
        marker.write_text("unmanaged", encoding="utf-8")
        with patch.object(gs, "equilibrium", wraps=gs.equilibrium) as solver:
            gs.phase_data(accuracy=TinyAccuracy(.2), cache_dir=self.cache)
            self.assertEqual(solver.call_count, 1)
        self.assertFalse(list(self.cache.glob("*/source-response-curves*.npz")))
        self.assertEqual(len(list(self.cache.glob("*/ground-states.json"))), 1)
        with patch.object(gs, "XMAX", gs.XMAX+.1), patch.object(gs, "equilibrium", wraps=gs.equilibrium) as solver:
            changed = self.phase()
            self.assertEqual(solver.call_count, 1)
            self.assertGreater(changed["x"].max(), first["x"].max())
            with patch.object(gs, "equilibrium", side_effect=AssertionError("current run recomputed")):
                self.assert_data_equal(changed, self.phase())
        self.assertEqual(len(list(self.cache.glob("*/ground-states.json"))), 1)
        self.assertEqual(marker.read_text(encoding="utf-8"), "unmanaged")
        with patch.object(gs, "equilibrium", wraps=gs.equilibrium) as solver:
            restored = self.phase()
            self.assertEqual(solver.call_count, 1)
        self.assert_data_equal({name: first[name] for name in restored}, restored)

    def test_missing_and_corrupt_entries_warn_and_recompute(self):
        for problem in ("arrays_missing", "manifest_missing", "bad_json", "bad_zip",
                        "bad_metadata", "bad_shape", "unnormalized", "bad_energy", "bad_fraction", "object_array"):
            with self.subTest(problem=problem):
                self.cache = Path(self.temporary.name) / problem
                expected = self.phase()
                arrays_path = next(self.cache.glob("*/ground-states.npz"))
                manifest_path = next(self.cache.glob("*/ground-states.json"))
                if problem == "arrays_missing":
                    arrays_path.unlink()
                elif problem == "manifest_missing":
                    manifest_path.unlink()
                elif problem == "bad_json":
                    manifest_path.write_text("{", encoding="utf-8")
                elif problem == "bad_zip":
                    arrays_path.write_bytes(b"broken npz")
                elif problem == "bad_metadata":
                    record = json.loads(manifest_path.read_text(encoding="utf-8"))
                    record["metadata"] = None
                    manifest_path.write_text(json.dumps(record), encoding="utf-8")
                else:
                    bad = {name: value.copy() for name, value in expected.items()}
                    if problem == "bad_shape":
                        bad["psi"] = bad["psi"][..., :-1]
                    elif problem == "unnormalized":
                        bad["psi"] *= .5
                    elif problem == "bad_energy":
                        bad["energy"] += 1
                    elif problem == "bad_fraction":
                        bad["condensate_fraction"][:] = np.nan
                    else:
                        bad["psi"] = np.asarray(bad["psi"], dtype=object)
                    self.reseal(arrays_path, manifest_path, bad)
                with self.assertWarns(RuntimeWarning), \
                        patch.object(gs, "equilibrium", wraps=gs.equilibrium) as solver:
                    self.assert_data_equal(expected, self.phase())
                    self.assertEqual(solver.call_count, 1)

    def test_response_upgrade_batches_and_exact_hit(self):
        base = self.phase()
        self.assertFalse(list(self.cache.glob("*/source-response-curves*.json")))
        with patch.object(gs, "equilibrium", side_effect=AssertionError("states recomputed")), \
                patch.object(gs, "_batch_size", return_value=3), \
                patch.object(gs, "ground_state", wraps=gs.ground_state) as solver:
            upgraded = self.phase(include_responses=True)
            self.assertGreater(solver.call_count, 1)
            for call in solver.call_args_list:
                self.assertLessEqual(np.asarray(call.args[0]).size, 3)
        self.assert_data_equal(base, {key: upgraded[key] for key in base})
        self.assertEqual(upgraded["source_m"].shape, (5, 4, 7))
        expected_max = max(gs.ALPHA_MAX, 1.15 * float(base["alpha0"].max()))
        self.assertEqual(upgraded["source_alpha"][-1], expected_max)
        self.assertGreater(expected_max, gs.ALPHA_MAX)
        for row, column in ((0, 0), (4, 3)):
            m, _, energy = gs.response(base["x"][row, column], base["mu"][row, column],
                                        upgraded["source_alpha"], accuracy=self.accuracy)
            np.testing.assert_allclose(upgraded["source_m"][row, column], m, atol=1e-13)
            np.testing.assert_allclose(upgraded["source_energy"][row, column], energy, atol=1e-13)
        with patch.object(gs, "equilibrium", side_effect=AssertionError("states recomputed")), \
                patch.object(gs, "response", side_effect=AssertionError("lookup recomputed")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("diagonalization called")):
            self.assert_data_equal(upgraded, self.phase(include_responses=True))
        record = json.loads(next(self.cache.glob("*/source-response-curves*.json")).read_text(encoding="utf-8"))
        self.assertEqual(record["metadata"]["source_response"]["alpha_max"], expected_max)

    def test_degenerate_viewer_endpoint_is_right_limit_only(self):
        class DegenerateAccuracy(TinyAccuracy):
            phase_grid = property(lambda self: (3, 1))
        with patch.multiple(gs, XMAX=.5, MUMIN=-.25, MUMAX=2.75):
            data = gs.phase_data(accuracy=DegenerateAccuracy(.1), cache_dir=self.cache,
                                 include_responses=True)
            expected = np.sqrt(data["mu"] - data["x"] + 1) / 2
            np.testing.assert_allclose(data["source_m"][..., 0], expected, atol=1e-14)
            m, _, _ = gs.response(data["x"], data["mu"], 0, accuracy=self.accuracy)
            np.testing.assert_array_equal(m, 0.)
            with patch.object(np.linalg, "eigh", side_effect=AssertionError("diagonalization called")):
                hit = gs.phase_data(accuracy=DegenerateAccuracy(.1), cache_dir=self.cache,
                                    include_responses=True)
            self.assert_data_equal(data, hit)

    def test_corrupt_response_preserves_states(self):
        original = self.phase(include_responses=True)
        next(self.cache.glob("*/source-response-curves*.npz")).write_bytes(b"interrupted lookup")
        with self.assertWarns(RuntimeWarning), \
                patch.object(gs, "equilibrium", side_effect=AssertionError("states recomputed")):
            self.assert_data_equal(original, self.phase(include_responses=True))

    def test_interrupted_manifest_commit_is_not_a_hit(self):
        replace = state_cache.os.replace
        calls = []

        def interrupt_second(source, destination):
            calls.append(destination)
            if len(calls) == 2:
                raise OSError("simulated interruption")
            replace(source, destination)

        with patch.object(state_cache.os, "replace", side_effect=interrupt_second):
            with self.assertRaisesRegex(OSError, "simulated interruption"):
                self.phase()
        self.assertEqual(len(list(self.cache.glob("*/*"))), 0)
        with patch.object(gs, "equilibrium", wraps=gs.equilibrium) as solver:
            self.phase()
            self.assertEqual(solver.call_count, 1)

    def test_auxiliary_datasets_reuse_all_solves(self):
        self.phase(include_responses=True)
        pointer = (self.cache / "last_run.json").read_bytes()
        contour = gs.density_contours(accuracy=self.accuracy, cache_dir=self.cache)
        horizontal = gs.horizontal_data(accuracy=self.accuracy, cache_dir=self.cache)
        response = gs.response_data(accuracy=self.accuracy, cache_dir=self.cache)
        with patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")), \
                patch.object(gs, "response", side_effect=AssertionError("response called")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("diagonalization called")):
            repeated = gs.density_contours(accuracy=self.accuracy, cache_dir=self.cache)
            self.assert_data_equal(horizontal, gs.horizontal_data(accuracy=self.accuracy, cache_dir=self.cache))
            self.assert_data_equal(response, gs.response_data(accuracy=self.accuracy, cache_dir=self.cache))
        for first, second in zip(contour, repeated):
            for expected, actual in zip(first, second):
                np.testing.assert_array_equal(expected, actual)
        self.assertIsInstance(horizontal["critical"], float)
        self.assertEqual((self.cache / "last_run.json").read_bytes(), pointer)
        self.assertEqual(len(list(self.cache.glob("*/*.npz"))), 5)
        gs.phase_data(accuracy=TinyAccuracy(.2), cache_dir=self.cache)
        self.assertEqual([path.name for path in self.cache.glob("*/*.npz")], ["ground-states.npz"])
        self.assertEqual({path.name for path in self.cache.iterdir() if path.is_dir()}, {"phase-diagram"})

    @patch.multiple(gs, MUMIN=.925, MUMAX=.929)
    def test_clipped_repeated_contour_segments_cache_losslessly(self):
        class ClippedAccuracy(TinyAccuracy):
            contour_points = property(lambda self: 6)
            tolerance = property(lambda self: 1e-8)
        accuracy = ClippedAccuracy(.1)
        curves = gs.density_contours(.5, cutoff=4, accuracy=accuracy, cache_dir=self.cache)
        self.assertEqual([item[0] for item in curves], [1.25, 1.25])
        manifest = next(self.cache.glob("*/density-level-curves.json"))
        record = json.loads(manifest.read_text(encoding="utf-8"))
        self.assertEqual(record["metadata"]["parameters"]["phase_mu_range"], [.925, .929])
        self.assertGreater(len(record["metadata"]["parameters"]["density_levels"]), len(curves))
        with np.load(manifest.with_suffix(".npz"), allow_pickle=False) as archive:
            self.assertEqual(archive["x"].ndim, 1)
            self.assertEqual(archive["offsets"].shape, (3,))
            data = {name: archive[name] for name in archive.files}
        with patch.object(gs, "equilibrium", side_effect=AssertionError("cached contour solve")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("cached diagonalization")):
            repeated = gs.density_contours(.5, cutoff=4, accuracy=accuracy, cache_dir=self.cache)
        for first, second in zip(curves, repeated):
            for a, b in zip(first, second):
                np.testing.assert_array_equal(a, b)
        data["offsets"][0] = 1
        self.reseal(manifest.with_suffix(".npz"), manifest, data)
        with self.assertWarns(RuntimeWarning):
            repaired = gs.density_contours(.5, cutoff=4, accuracy=accuracy, cache_dir=self.cache)
        for first, second in zip(curves, repaired):
            for a, b in zip(first, second):
                np.testing.assert_array_equal(a, b)

    @patch.multiple(gs, MUMIN=-2., MUMAX=-1.)
    def test_empty_vacuum_contour_cache_hit_needs_no_solve(self):
        with patch.object(gs, "equilibrium", side_effect=AssertionError("vacuum solve")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("vacuum diagonalization")):
            for _ in range(2):
                self.assertEqual(gs.density_contours(.2, accuracy=self.accuracy, cache_dir=self.cache), [])
        with np.load(next(self.cache.glob("*/density-level-curves.npz")), allow_pickle=False) as archive:
            self.assertEqual(archive["x"].shape, (0,))
            np.testing.assert_array_equal(archive["offsets"], [0.])
        summary = json.loads((self.cache / "last_run.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["density_levels"], {"count": 0})

    def test_old_save_survives_computation_validation_and_publication_failures(self):
        previous = self.phase(include_responses=True)

        def snapshot():
            return {str(path.relative_to(self.cache)): (path.read_bytes(), path.stat().st_mtime_ns)
                    for path in self.cache.rglob("*") if path.is_file()}

        original = snapshot()
        with patch.object(gs, "equilibrium", side_effect=RuntimeError("failed computation")):
            with self.assertRaisesRegex(RuntimeError, "failed computation"):
                gs.phase_data(accuracy=TinyAccuracy(.2), cache_dir=self.cache)
        self.assertEqual(snapshot(), original)
        accuracy = TinyAccuracy(.2)
        fresh = gs.phase_data(accuracy=accuracy)
        metadata = state_cache.phase_metadata(accuracy, np.linspace(0, gs.XMAX, 5),
                                               np.linspace(gs.MUMIN, gs.MUMAX, 6))
        invalid = {**fresh, "psi": fresh["psi"] * .5}
        with self.assertRaises(AssertionError):
            state_cache.save(self.cache, metadata, "states", invalid)
        self.assertEqual(snapshot(), original)
        with patch.object(np, "savez_compressed", side_effect=OSError("failed staging")):
            with self.assertRaisesRegex(OSError, "failed staging"):
                state_cache.save(self.cache, metadata, "states", fresh)
        self.assertEqual(snapshot(), original)
        replace = state_cache.os.replace
        interrupted = False

        def fail_registry_once(source, target):
            nonlocal interrupted
            if Path(target) == self.cache / "cache-manifest.json" and not interrupted:
                interrupted = True
                raise OSError("failed publication")
            return replace(source, target)

        with patch.object(state_cache.os, "replace", side_effect=fail_registry_once):
            with self.assertRaisesRegex(OSError, "failed publication"):
                state_cache.save(self.cache, metadata, "states", fresh)
        self.assertTrue(interrupted)
        self.assertEqual(snapshot(), original)
        self.assertFalse(list(self.cache.glob("pending-save-*")))
        with patch.object(gs, "equilibrium", side_effect=AssertionError("old state lost")), \
                patch.object(gs, "response", side_effect=AssertionError("old lookup lost")):
            self.assert_data_equal(previous, self.phase(include_responses=True))

    def test_unmanaged_target_is_not_overwritten_or_used_to_clear_old_save(self):
        self.phase()
        foreign = self.cache / "sample-response-curves" / "sample-response-curves.npz"
        foreign.parent.mkdir()
        foreign.write_bytes(b"unmanaged data")
        before = {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()}
        with self.assertWarns(RuntimeWarning), self.assertRaisesRegex(ValueError, "unmanaged file"):
            gs.response_data(accuracy=TinyAccuracy(.2), cache_dir=self.cache)
        self.assertEqual(before, {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()})

    def test_summary_uses_actual_grid_ranges_and_api_overrides(self):
        metadata = state_cache.phase_metadata(self.accuracy, np.linspace(0, .123, 5),
                                               np.linspace(-1., 4., 6))
        summary = state_cache.last_run_parameters(metadata)
        self.assertEqual(summary["phase_x_range"], {"start": 0., "end": .123})
        self.assertEqual(summary["phase_mu_range"], {"start": -1., "end": 4.})
        metadata = state_cache.dataset_metadata(self.accuracy, "density_contours", xmax=.8, cutoff=11)
        summary = state_cache.last_run_parameters(metadata)
        self.assertEqual(summary["cutoff"], 11)
        self.assertEqual(summary["contour_xmax"], .8)
        self.assertEqual(summary["overrides"], {"xmax": .8, "cutoff": 11})

    def test_replacement_rejects_registry_paths_outside_cache(self):
        self.phase()
        registry = self.cache / "cache-manifest.json"
        record = json.loads(registry.read_text(encoding="utf-8"))
        record["entries"][0]["arrays"] = "../outside.npz"
        record["entries"][0]["manifest"] = "../outside.json"
        registry.write_text(json.dumps(record), encoding="utf-8")
        before = {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()}
        with self.assertRaisesRegex(ValueError, "Unrecognized managed cache paths"):
            gs.phase_data(accuracy=TinyAccuracy(.2), cache_dir=self.cache)
        self.assertEqual(before, {path: path.read_bytes() for path in self.cache.rglob("*") if path.is_file()})

    def test_last_run_summary_records_hits_without_rewriting_arrays(self):
        self.phase()
        pointer_path = self.cache / "last_run.json"
        record = json.loads(pointer_path.read_text(encoding="utf-8"))
        self.assertEqual(record["precision"], self.accuracy.precision)
        self.assertEqual(record["cutoff"], self.accuracy.cutoff)
        self.assertEqual(record["phase_grid"], {"mu_cells": 5, "x_cells": 4})
        self.assertEqual(record["grids"]["x_edges"], {"start": 0., "end": gs.XMAX,
                                                     "step": gs.XMAX / 4, "count": 5})
        self.assertNotIn("viewer_source_alpha", record)
        self.phase(include_responses=True)
        record = json.loads(pointer_path.read_text(encoding="utf-8"))
        self.assertEqual(record["viewer_source_alpha"]["count"], self.accuracy.viewer_source_points)
        self.assertEqual(record["sample_x"]["point_1"], gs.SAMPLE_X[0])
        self.assertEqual(record["density_levels"]["count"], len(gs.DENSITY_LEVELS))

        def check_parameters(value):
            if isinstance(value, dict):
                for name, item in value.items():
                    self.assertNotIn(name, {"metadata", "state_manifest", "response_manifest", "sha256",
                                            "solver", "implementation_sha256", "state_convention"})
                    check_parameters(item)
            else:
                self.assertTrue(value is None or isinstance(value, (int, float, bool)), repr(value))

        check_parameters(record)
        arrays = {path: (path.read_bytes(), path.stat().st_mtime_ns)
                  for path in self.cache.glob("*/*.npz")}
        pointer_path.write_text("{}", encoding="utf-8")
        with patch.object(state_cache, "save", side_effect=AssertionError("cache arrays rewritten")), \
                patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")), \
                patch.object(gs, "response", side_effect=AssertionError("response called")):
            self.phase(include_responses=True)
        self.assertEqual(json.loads(pointer_path.read_text(encoding="utf-8")), record)
        for path, (contents, modified) in arrays.items():
            self.assertEqual(path.read_bytes(), contents)
            self.assertEqual(path.stat().st_mtime_ns, modified)

    def test_interrupted_last_run_commit_preserves_previous_pointer(self):
        self.phase()
        pointer_path = self.cache / "last_run.json"
        previous = pointer_path.read_bytes()
        with patch.object(state_cache.os, "replace", side_effect=OSError("pointer interruption")):
            with self.assertRaisesRegex(OSError, "pointer interruption"):
                self.phase()
        self.assertEqual(pointer_path.read_bytes(), previous)
        self.assertEqual({path.name for path in self.cache.iterdir() if path.is_file()},
                         {"last_run.json", "cache-manifest.json"})

    def test_uncached_library_use_and_default_viewer_precision(self):
        before = set(self.cache.iterdir())
        data = gs.phase_data(accuracy=self.accuracy)
        self.assertIn("psi", data)
        self.assertEqual(set(self.cache.iterdir()), before)
        self.assertEqual(Accuracy(1.).viewer_source_points, 121)
        self.assertEqual(state_cache.DEFAULT_CACHE_DIR, Path(gs.__file__).resolve().parent / "solved-ground-states")


if __name__ == "__main__":
    unittest.main()
