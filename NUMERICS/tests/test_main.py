"""Tiny startup-flow checks; PDFs and native windows are stubbed.

From NUMERICS: python -B -m unittest discover -s tests -v.
Numerical files and run summaries stay in temporary project working folders.
"""

import base64
from contextlib import ExitStack, nullcontext
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zlib

import numpy as np

import ground_state as gs
import main
import settings
import state_cache
from settings import Accuracy


class TinyAccuracy(Accuracy):
    cutoff = property(lambda self: 8)
    tolerance = property(lambda self: 1e-7)
    phase_grid = property(lambda self: (3, 2))
    viewer_source_points = property(lambda self: 5)
    source_points = property(lambda self: 5)
    contour_points = property(lambda self: 2)
    horizontal_points = property(lambda self: 4)
    onset_points = property(lambda self: 2)


def web_fixture(rows, cols, amplitudes, samples):
    """Synthetic vacuum, insulating and superfluid readouts, with distinct m0 and alpha0."""
    x_edges, mu_edges = np.linspace(0, .5, cols+1), np.linspace(-.2, 4.5, rows+1)
    x, mu = np.meshgrid((x_edges[1:] + x_edges[:-1])/2, (mu_edges[1:] + mu_edges[:-1])/2)
    fraction = np.resize([np.nan, 0., .5, 1.], x.shape)
    alpha = np.nan_to_num(fraction)
    source = np.linspace(0, 2, samples)
    psi = x[..., None] + np.arange(amplitudes)
    psi[0, 0] = -0.
    data = {"x": x, "mu": mu, "rho0": np.where(np.isnan(fraction), 0., 1.),
            "alpha0": alpha, "m0": np.nextafter(alpha, 0.), "energy": -mu,
            "condensate_fraction": fraction, "source_alpha": source, "psi": psi,
            "source_m": x[..., None] * source, "source_energy": mu[..., None] - source + source**2}
    metadata = {"grid": {"x_edges": x_edges, "mu_edges": mu_edges},
                "parameters": {"precision": .1, "boundary_points": 101}}
    run = state_cache.PhaseRun(metadata, {"states": "a"*64, "responses": "b"*64}, updated=True)
    return data, run


class MainFlowTests(unittest.TestCase):
    accuracy = TinyAccuracy(.1)

    def setUp(self):
        numerics = Path(__file__).resolve().parents[1]
        research = numerics.parents[1]
        working = research / "AGENTS"
        if not ((research / "AGENTS.md").is_file() and working.is_dir()
                and working.resolve().is_relative_to(research)):
            working = numerics
        working = working.resolve(strict=True)
        temporary = tempfile.TemporaryDirectory(prefix="main-flow-check-", dir=working)
        self.working = Path(temporary.name).resolve(strict=True)
        self.assertEqual(self.working.parent, working)
        self.addCleanup(temporary.cleanup)
        self.cache = self.working / "cache"
        self.output = self.working / "figures"
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.render = stack.enter_context(patch("figures.save_themes"))
        self.monitor = object()
        stack.enter_context(patch.object(main, "_launch_monitor", return_value=self.monitor))
        self.window_helper = main.open_explorer
        self.popup = stack.enter_context(patch.object(main, "open_explorer"))
        stack.enter_context(patch("builtins.print"))
        self.apis = {}
        for name in ("phase_data", "density_contours", "horizontal_data", "response_data"):
            original = getattr(main, name)

            def quiet(*args, _original=original, **kwargs):
                kwargs["progress"] = False
                return _original(*args, **kwargs)

            self.apis[name] = stack.enter_context(patch.object(main, name, side_effect=quiet))

    def prepare(self, selected=(2, 6), cache=None, output=None):
        return main.generate_figures(self.accuracy, set(selected), output or self.output,
                                     cache_dir=cache or self.cache)

    def snapshot(self):
        return {str(path.relative_to(self.working)): (path.read_bytes(), path.stat().st_mtime_ns)
                for path in self.working.rglob("*") if path.is_file()}

    def assert_data_equal(self, first, second):
        self.assertEqual(set(first), set(second))
        for name in first:
            np.testing.assert_array_equal(first[name], second[name], err_msg=name)

    def assert_miss_prepares_before_popup(self, accuracy=None, cache=None, selected=(2, 6)):
        accuracy = accuracy or self.accuracy
        cache = cache or self.cache
        ready = {"ready": object()}
        events = []

        def prepare(*args, **kwargs):
            events.append("prepare")
            return ready

        def popup(observed_accuracy, observed_data, monitor):
            self.assertIs(monitor, self.monitor)
            events.append("popup")
            self.assertIs(observed_accuracy, accuracy)
            self.assertIs(observed_data, ready)

        with patch.object(main, "generate_figures", side_effect=prepare) as pipeline, \
                patch.object(main, "open_explorer", side_effect=popup), \
                patch.object(main, "load_phase_run", wraps=state_cache.load_phase_run) as probe:
            result = main.run_explorer(accuracy, cache, selected=set(selected), output=self.output)
        self.assertIs(result, ready)
        self.assertEqual(events, ["prepare", "popup"])
        pipeline.assert_called_once_with(accuracy, set(selected), self.output, cache_dir=cache)
        probe.assert_called_once_with(cache, accuracy)

    def test_noninteractive_always_prepares_complete_viewer_lookup(self):
        data = self.prepare(selected=(3,))
        self.apis["phase_data"].assert_called_once_with(
            accuracy=self.accuracy, progress=True, cache_dir=self.cache, include_responses=True)
        self.assertEqual(data["source_m"].shape, (3, 2, 5))
        self.assertEqual(data["source_energy"].shape, (3, 2, 5))
        self.assertEqual(data["psi"].shape, (3, 2, 9))
        self.assertEqual(self.render.call_args.args[0].name, "horizontal_observables.pdf")
        self.assertEqual(self.render.call_count, 1)
        self.popup.assert_not_called()
        self.assert_data_equal(data, state_cache.load_phase_run(self.cache, self.accuracy))
        metadata = json.loads((self.output / "run_settings.json").read_text(encoding="utf-8"))
        self.assertEqual(metadata["figures"], [3])

    def test_warm_interactive_only_reads_cache_and_opens_popup(self):
        previous = self.prepare()
        before = self.snapshot()
        with patch.object(main, "generate_figures", side_effect=AssertionError("PDF pipeline called")) as pipeline, \
                patch.object(main, "phase_data", side_effect=AssertionError("phase API called")), \
                patch.object(main, "load_phase_run", wraps=state_cache.load_phase_run) as probe, \
                patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")), \
                patch.object(gs, "response", side_effect=AssertionError("response called")), \
                patch.object(gs, "ground_state", side_effect=AssertionError("ground_state called")), \
                patch.object(gs, "_phase_responses", side_effect=AssertionError("lookup computed")), \
                patch.object(np.linalg, "eigh", side_effect=AssertionError("diagonalization called")):
            ready = main.run_explorer(self.accuracy, self.cache, selected={5}, output=self.output)
        pipeline.assert_not_called()
        probe.assert_called_once_with(self.cache, self.accuracy)
        self.popup.assert_called_once_with(self.accuracy, ready, self.monitor)
        self.assertIs(self.popup.call_args.args[1], ready)
        self.assert_data_equal(previous, ready)
        self.assertEqual(self.snapshot(), before)

    def test_cold_interactive_uses_same_pipeline_and_single_handoff(self):
        selected = {1, 2, 3, 4, 5, 6}
        direct = self.prepare(selected=selected)
        direct_files = [call.args[0].name for call in self.render.call_args_list]
        direct_api_counts = {name: api.call_count for name, api in self.apis.items()}
        self.render.reset_mock()
        for api in self.apis.values():
            api.reset_mock()
        cold_cache = self.working / "cold-cache"
        cold_output = self.working / "cold-figures"
        actual = main.generate_figures
        events = []
        handed_off = []

        def common(*args, **kwargs):
            events.append("prepare")
            value = actual(*args, **kwargs)
            handed_off.append(value)
            return value

        def popup(accuracy, value, monitor):
            self.assertIs(monitor, self.monitor)
            events.append("popup")
            self.assertIs(value, handed_off[0])

        with patch.object(main, "generate_figures", side_effect=common) as pipeline, \
                patch.object(main, "open_explorer", side_effect=popup), \
                patch.object(main, "load_phase_run", wraps=state_cache.load_phase_run) as probe, \
                patch.object(gs, "_phase_responses", wraps=gs._phase_responses) as lookup:
            ready = main.run_explorer(self.accuracy, cold_cache, selected=selected, output=cold_output)
        pipeline.assert_called_once_with(self.accuracy, selected, cold_output, cache_dir=cold_cache)
        probe.assert_called_once_with(cold_cache, self.accuracy)
        self.assertEqual(lookup.call_count, 1)
        self.assertEqual(events, ["prepare", "popup"])
        self.assertEqual([call.args[0].name for call in self.render.call_args_list], direct_files)
        self.assertEqual({name: api.call_count for name, api in self.apis.items()}, direct_api_counts)
        self.assert_data_equal(direct, ready)

    def test_changed_precision_or_ranges_prepare_before_popup(self):
        self.prepare()
        before = self.snapshot()
        self.assert_miss_prepares_before_popup(accuracy=TinyAccuracy(.2))
        self.assertEqual(self.snapshot(), before)
        with patch.object(settings, "XMAX", settings.XMAX + .1):
            self.assert_miss_prepares_before_popup()
        self.assertEqual(self.snapshot(), before)

    def test_state_only_and_missing_or_corrupt_lookup_take_common_path(self):
        for problem in ("state_only", "missing_arrays", "corrupt_arrays", "corrupt_manifest"):
            with self.subTest(problem=problem):
                cache = self.working / problem
                if problem == "state_only":
                    gs.phase_data(accuracy=self.accuracy, cache_dir=cache)
                else:
                    self.prepare(cache=cache, output=self.working / (problem + "-figures"))
                    arrays = next(cache.glob("*/source-response-curves.npz"))
                    if problem == "missing_arrays":
                        arrays.unlink()
                    elif problem == "corrupt_arrays":
                        arrays.write_bytes(b"broken lookup")
                    else:
                        arrays.with_suffix(".json").write_text("{", encoding="utf-8")
                before = self.snapshot()
                context = nullcontext() if problem == "state_only" else self.assertWarns(RuntimeWarning)
                with context:
                    self.assert_miss_prepares_before_popup(cache=cache, selected={6})
                self.assertEqual(self.snapshot(), before)

    def test_loader_miss_does_not_create_cache_directory(self):
        self.assertIsNone(state_cache.load_phase_run(self.cache, self.accuracy))
        self.assertFalse(self.cache.exists())
        self.assertIsNone(state_cache.load_phase_run(None, self.accuracy))

    def test_loader_trusts_arrays_and_manifests_instead_of_last_run_summary(self):
        previous = self.prepare()
        (self.cache / "last_run.json").write_text('{"precision":999}', encoding="utf-8")
        before = self.snapshot()
        self.assert_data_equal(previous, state_cache.load_phase_run(self.cache, self.accuracy))
        self.assertEqual(self.snapshot(), before)

    def test_incomplete_cold_upgrade_reuses_states_and_computes_lookup_once(self):
        gs.phase_data(accuracy=self.accuracy, cache_dir=self.cache)
        states = next(self.cache.glob("*/ground-states.npz"))
        original = states.read_bytes(), states.stat().st_mtime_ns
        for problem in ("state_only", "corrupt_lookup"):
            with self.subTest(problem=problem):
                if problem == "corrupt_lookup":
                    next(self.cache.glob("*/source-response-curves.npz")).write_bytes(b"broken")
                context = nullcontext() if problem == "state_only" else self.assertWarns(RuntimeWarning)
                self.popup.reset_mock()
                with context, patch.object(gs, "equilibrium", side_effect=AssertionError("states recomputed")), \
                        patch.object(gs, "_phase_responses", wraps=gs._phase_responses) as lookup:
                    ready = main.run_explorer(self.accuracy, self.cache, selected={2}, output=self.output)
                self.assertEqual(lookup.call_count, 1)
                self.popup.assert_called_once_with(self.accuracy, ready, self.monitor)
                self.assertEqual((states.read_bytes(), states.stat().st_mtime_ns), original)

    def test_window_helper_only_draws_supplied_data(self):
        ready = {"already": "prepared"}
        with patch("matplotlib.use") as backend, patch("matplotlib.pyplot.show") as show, \
                patch("explorer.explorer_figure") as draw, \
                patch.object(main, "phase_data", side_effect=AssertionError("phase loaded again")), \
                patch.object(state_cache, "load_phase_run", side_effect=AssertionError("cache loaded again")), \
                patch.object(gs, "equilibrium", side_effect=AssertionError("equilibrium called")):
            self.window_helper(self.accuracy, ready)
        backend.assert_called_once_with("TkAgg")
        self.assertIs(draw.call_args.args[0], ready)
        window = draw.return_value.canvas.manager.window
        window.state.assert_called_once_with("zoomed")
        window.attributes.assert_not_called()
        self.assertEqual(window.bind.call_args.args[0], "<Escape>")
        window.bind.call_args.args[1](None)
        window.state.assert_called_with("normal")
        show.assert_called_once_with(block=True)

    def test_web_encoding_reference(self):
        import figures

        words = figures._encode_series(np.array([1., .5, .25]))
        self.assertEqual(words.tolist(), [0x7fe0000000000000, 0xff5fffffffffffff, 0x813fffffffffffff])
        planes = words.view(np.uint8).reshape(-1, 8).T.tobytes()
        self.assertEqual(planes.hex(), "00ffff"*6 + "e05f3f7fff81")

    def test_web_tiles_round_trip_and_replace(self):
        import figures

        folder = self.working / state_cache.WEB_DIRECTORY
        for rows, cols, amplitudes, samples in [(25, 27, 4, 8), (2, 3, 3, 5)]:
            data, run = web_fixture(rows, cols, amplitudes, samples)
            figures.save_web_explorer(self.working, data, run)
            grid = json.loads((folder / "grid.js").read_text().strip().removeprefix("const phaseGrid = ")[:-1])
            self.assertEqual((len(grid["mu"]), len(grid["x"])), (rows, cols))
            self.assertEqual(grid["source"], data["source_alpha"].tolist())
            self.assertEqual(grid["cutoff"], amplitudes - 1)
            self.assertEqual(grid["colors"][::255], ["#ffffff", "#000000"])
            self.assertEqual(len(grid["colors"]), 256)
            self.assertEqual((grid["xMin"], grid["xMax"], grid["muMin"], grid["muMax"]), (0., .5, -.2, 4.5))
            self.assertEqual((grid["precision"], grid["boundaryPoints"]), (.1, 101))
            self.assertEqual((grid["observableMax"], grid["responseMax"]), (1., 2.12))
            delta = data["source_energy"] - data["source_energy"][..., :1]
            pad = .06 * (delta.max() - delta.min())
            self.assertEqual((grid["energyMin"], grid["energyMax"]), (delta.min()-pad, delta.max()+pad))
            expected = hashlib.sha256(("float64-v1:24:7:" + "a"*64 + ":" + "b"*64).encode())
            self.assertEqual(grid["version"], expected.hexdigest()[:16])
            indices = np.frombuffer(zlib.decompress(base64.b64decode(grid["map"])), "<u2")
            np.testing.assert_array_equal(indices, np.resize([256, 0, 128, 255], rows*cols))
            origins = [(r, c) for r in range(0, rows, 24) for c in range(0, cols, 24)]
            self.assertEqual(len(list((folder / "tiles").iterdir())), len(origins))
            for number, (row, col) in enumerate(origins):
                script = (folder / "tiles" / f"{number}.js").read_text().strip()
                args = json.loads("[" + script.removeprefix("registerPhaseTile(")[:-2] + "]")
                self.assertEqual(args[:2], [number, grid["version"]])
                raw = zlib.decompress(base64.b64decode(args[2], validate=True))
                tile = np.s_[row:row+24, col:col+24]
                cells = data["rho0"][tile].size
                self.assertEqual(len(raw), 8*cells*(6 + amplitudes + 2*samples))
                values = [data[k][tile] for k in ("rho0", "alpha0", "condensate_fraction", "energy", "m0")]
                values.append(data["energy"][tile] - data["source_energy"][tile][..., 0])
                self.assertEqual(raw[:48*cells], np.stack(values, axis=-1).astype("<f8").tobytes())

                # Invert the browser codec independently, comparing the original IEEE bits.
                planes = np.frombuffer(raw, np.uint8, offset=48*cells).reshape(8, -1)
                z = np.frombuffer(planes.T.tobytes(), "<u8").reshape(cells, -1)
                words = (z >> 1) ^ (0 - (z & 1))
                blocks = np.split(words, [amplitudes, amplitudes + samples], axis=1)
                for name, block in zip(("psi", "source_m", "source_energy"), blocks):
                    for _ in range(7):
                        block = np.cumsum(block, axis=1, dtype=np.uint64)
                    self.assertEqual(block.astype("<u8").tobytes(), data[name][tile].astype("<f8").tobytes())

        before = self.snapshot()
        with patch.object(figures, "_tile_bytes", side_effect=OSError("interrupted")):
            with self.assertRaisesRegex(OSError, "interrupted"):
                figures.save_web_explorer(self.working, data, run)
        self.assertEqual(self.snapshot(), before)

    def test_web_publish_restores_previous_folder_on_rename_error(self):
        import figures

        folder = self.working / state_cache.WEB_DIRECTORY
        data, run = web_fixture(2, 3, 4, 5)
        figures.save_web_explorer(self.working, data, run)
        before = self.snapshot()
        rename = Path.rename

        def locked(path, destination):
            if destination == folder and path.name == "new":
                raise PermissionError("locked")
            return rename(path, destination)

        with patch.object(Path, "rename", locked), self.assertRaisesRegex(PermissionError, "locked"):
            figures.save_web_explorer(self.working, data, run)
        self.assertEqual(self.snapshot(), before)
        (folder / "notes.txt").write_text("keep")
        with self.assertRaisesRegex(ValueError, "Unexpected files"):
            figures.save_web_explorer(self.working, data, run)
        self.assertEqual((folder / "notes.txt").read_text(), "keep")

    def test_web_export_runs_only_on_fresh_phase_data(self):
        import figures

        # Exact atomic fixtures exercise the real cache without solving a Hamiltonian.
        def states(x, mu, **kwargs):
            k = np.maximum(0, np.ceil(mu-x)).astype(int)
            return np.zeros_like(x), k.astype(float), k*((k-1)/2+x-mu), np.eye(9)[k]

        def curves(x, mu, maximum, **kwargs):
            source = np.linspace(0, maximum, self.accuracy.viewer_source_points)
            return {"source_alpha": source, "source_m": np.zeros(x.shape + source.shape),
                    "source_energy": states(x, mu)[2][..., None] + source**2}

        with patch.object(gs, "equilibrium", side_effect=states), \
                patch.object(gs, "_phase_responses", side_effect=curves), \
                patch.object(gs, "ground_state", side_effect=AssertionError("solver called")), \
                patch.object(figures, "save_web_explorer", wraps=figures.save_web_explorer) as export:
            self.prepare(selected=(2,))
            export.assert_called_once()
            folder = self.working / state_cache.WEB_DIRECTORY
            grid = json.loads((folder / "grid.js").read_text().strip().removeprefix("const phaseGrid = ")[:-1])
            files = [self.cache / "phase-diagram" / name
                     for name in ("ground-states.npz", "source-response-curves.npz")]
            hashes = [hashlib.sha256(path.read_bytes()).hexdigest() for path in files]
            version = hashlib.sha256(("float64-v1:24:7:" + ":".join(hashes)).encode()).hexdigest()[:16]
            self.assertEqual(grid["version"], version)
            export.reset_mock()
            self.prepare(selected=(2,))
            main.run_explorer(self.accuracy, self.cache, output=self.output)
            export.assert_not_called()
            next(self.cache.glob("*/source-response-curves.npz")).unlink()
            (folder / "tiles" / "99.js").write_text("stale")
            with self.assertWarns(RuntimeWarning):
                self.prepare(selected=(2,))
            export.assert_called_once()
            self.assertFalse((folder / "tiles" / "99.js").exists())
            export.reset_mock()
            files[0].write_bytes(b"damaged")
            with self.assertWarns(RuntimeWarning):
                self.prepare(selected=(2,))
            export.assert_called_once()

    def test_cli_allows_pdf_only_and_preserves_interactive_default(self):
        for args, interactive, selected in (([], True, {1, 2, 3, 4, 5, 6}),
                (["--no-explore", "--figure", "3"], False, {3}),
                (["--explore", "--figure", "6"], True, {6})):
            with self.subTest(args=args), patch("sys.argv", ["main.py", *args]), \
                    patch.object(main, "generate_figures") as pipeline, \
                    patch.object(main, "run_explorer") as viewer:
                main.main()
            if interactive:
                pipeline.assert_not_called()
                self.assertEqual(viewer.call_args.args[0].precision, 2)
                self.assertEqual(viewer.call_args.kwargs["selected"], selected)
            else:
                viewer.assert_not_called()
                self.assertEqual(pipeline.call_args.args[0].precision, 2)
                self.assertEqual(pipeline.call_args.args[1], selected)


if __name__ == "__main__":
    unittest.main()
