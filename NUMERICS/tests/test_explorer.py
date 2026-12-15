"""Headless viewer checks; run from NUMERICS with unittest discover -s tests -v."""

import io
import os
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

os.environ.setdefault("MPLCONFIGDIR", str(Path(__file__).resolve().parents[1] / ".matplotlib"))
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import figures
import ground_state as gs
import explorer
from explorer import explorer_figure, reference_amplitudes
from settings import Accuracy


class TinyAccuracy(Accuracy):
    @property
    def phase_grid(self):
        return 13, 4

    @property
    def viewer_source_points(self):
        return 11


class ExplorerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.accuracy = TinyAccuracy(.05)
        cls.data = gs.phase_data(accuracy=cls.accuracy, include_responses=True)
        cls.boundaries = [gs.boundary(n, accuracy=cls.accuracy)
                          for n in figures.lobe_occupations()]

    def setUp(self):
        self.figure = explorer_figure(self.data, self.boundaries)
        self.viewer = self.figure._ground_state_explorer

    def tearDown(self):
        plt.close("all")

    def test_hover_updates_every_panel_without_solving(self):
        row, column = 6, 3
        x, mu = self.data["x"][row, column], self.data["mu"][row, column]
        with patch.object(gs, "equilibrium", side_effect=AssertionError("unexpected solve")), \
                patch.object(gs, "ground_state", side_effect=AssertionError("unexpected solve")):
            self.viewer._on_motion(SimpleNamespace(inaxes=self.viewer.map_ax,
                                                   xdata=x-.0001, ydata=mu+.0001))
        self.assertEqual(self.viewer.selected_index, (row, column))
        np.testing.assert_array_equal([bar.get_height() for bar in self.viewer.state_bars],
                                      self.data["psi"][row, column])
        mi, coherent = reference_amplitudes(x, mu, self.data["rho0"][row, column],
                                             self.accuracy.cutoff)
        np.testing.assert_array_equal(self.viewer.mi_points.get_offsets()[:, 1], mi)
        np.testing.assert_array_equal(self.viewer.sf_points.get_offsets()[:, 1], coherent)
        np.testing.assert_array_equal(self.viewer.response_line.get_ydata(), self.data["source_m"][row, column])
        energy = self.data["source_energy"][row, column]
        np.testing.assert_array_equal(self.viewer.energy_line.get_ydata(), energy-energy[0])
        np.testing.assert_allclose(self.viewer.response_point.get_xdata(), [self.data["alpha0"][row, column]])
        self.assertIn(f"J = {x:.6g}", self.viewer.header.get_text())
        self.assertEqual(self.viewer.observable_names, ["rho0", "alpha0", "condensate_fraction"])
        self.assertEqual(len(self.viewer.bars), 3)
        for name, bar in zip(self.viewer.observable_names, self.viewer.bars):
            self.assertAlmostEqual(bar.get_height(), self.data[name][row, column])

    def test_labels_and_grid_readout_fit_both_orientations(self):
        view = self.viewer
        self.assertEqual(view.map_ax.yaxis.label.get_rotation(), 0)
        self.assertEqual(view.state_ax.yaxis.label.get_rotation(), 0)
        self.assertIn(r"\varphi_0", view.state_ax.get_ylabel())
        self.assertIn(r"E_0(\varphi_0)", view.energy_text.get_text())
        self.assertIn(r"\widetilde{E}_0(\alpha)", view.energy_ax.get_title())
        self.assertEqual(view.energy_ax.get_ylabel(), "")
        self.assertEqual(view.response_ax.get_legend().texts[1].get_text(), r"$\alpha$")
        hint = next(t for t in view.map_ax.texts if t.get_text().startswith("Hover"))
        self.figure.set_dpi(125)
        for width, height in ((10.8, 18), (15, 8)):
            with self.subTest(width=width), self.assertNoLogs("matplotlib._mathtext"):
                self.figure.set_size_inches(width, height)
                view._on_resize(None)
                self.figure.canvas.draw()
                self.assertLess(hint.get_window_extent().y1, view.map_ax.bbox.y0)
                self.assertLess(view.header.get_window_extent().y1, hint.get_window_extent().y0)
                self.assertGreater(view.header.get_window_extent().y0, 0)
                self.assertLess(view.energy_ax.title.get_window_extent().x1, self.figure.bbox.width)

    def test_explorer_uses_the_dark_page_and_theme_colours(self):
        from matplotlib.colors import to_rgba

        self.assertEqual(self.figure.get_facecolor(), to_rgba("#241F1F"))
        self.assertEqual(self.viewer.header.get_color(), figures.DARK_FONT)
        for ax in (self.viewer.map_ax, self.viewer.state_ax,
                   self.viewer.observables_ax, self.viewer.response_ax, self.viewer.energy_ax):
            self.assertEqual(ax.get_facecolor(), to_rgba("#241F1F"))
            self.assertEqual(ax.xaxis.label.get_color(), figures.DARK_FONT)
        self.assertEqual(self.viewer.state_bars[0].get_facecolor(), to_rgba(figures.DARK_COLOURS[0]))

    def test_dark_explorer_does_not_change_publication_theme_defaults(self):
        observed = []

        def draw():
            observed.append((plt.rcParams["text.color"], plt.rcParams["figure.facecolor"],
                             plt.rcParams["axes.prop_cycle"].by_key()["color"]))
            return object()

        before = plt.rcParams["text.color"]
        with patch.object(figures, "save"):
            figures.save_themes(Path("theme-check.pdf"), draw)
        self.assertEqual(observed[0], ("#000000", "#FFFFFF", figures.COLOURS))
        self.assertEqual(observed[1], (figures.DARK_FONT, "#241F1F", figures.DARK_COLOURS))
        self.assertEqual(plt.rcParams["text.color"], before)

    def test_analytic_references_have_the_requested_occupation_and_density(self):
        for mu, occupation in ((-.4, 0), (.4, 1), (1., 1), (1.2, 2), (3., 3)):
            mi, _ = reference_amplitudes(.25, mu+.25, 2.25, 40)
            expected = np.zeros(41)
            expected[occupation] = 1.
            np.testing.assert_array_equal(mi, expected)
        _, coherent = reference_amplitudes(.25, .5, 2.25, 40)
        self.assertTrue(np.all(coherent >= 0))
        self.assertAlmostEqual(np.sum(coherent**2), 1., places=13)
        self.assertAlmostEqual(np.sum(np.arange(41)*coherent**2), 2.25, places=13)
        self.assertAlmostEqual(coherent[0], np.exp(-2.25/2), places=15)
        # Do not renormalize the reference after clipping it to the display basis.
        _, clipped = reference_amplitudes(.25, .5, 2.25, 2)
        np.testing.assert_array_equal(clipped, coherent[:3])
        self.assertLess(np.sum(clipped**2), 1.)

    def test_same_cell_skips_drawing(self):
        row, column = self.viewer.selected_index
        with patch.object(self.figure.canvas, "blit") as blit, \
                patch.object(self.figure.canvas, "draw_idle") as draw:
            changed = self.viewer.update(self.data["x"][row, column], self.data["mu"][row, column])
        self.assertFalse(changed)
        blit.assert_not_called()
        draw.assert_not_called()

    def test_vacuum_is_normalized_and_fraction_is_undefined(self):
        row, column = np.argwhere(self.data["rho0"] == 0)[0]
        self.viewer.update(self.data["x"][row, column], self.data["mu"][row, column])
        self.assertEqual(self.viewer.state_bars[0].get_height(), 1.)
        np.testing.assert_array_equal(self.viewer.sf_points.get_offsets()[:, 1],
                                      [bar.get_height() for bar in self.viewer.state_bars])
        self.assertIn("vacuum", self.viewer.header.get_text())
        self.assertEqual(self.viewer.value_labels[2].get_text(), "undefined")
        self.assertTrue(all(np.isfinite(bar.get_height()) for bar in self.viewer.bars))
        self.assertIn("fraction undefined", self.viewer.energy_text.get_text())

    def test_unrelated_events_and_nonfinite_coordinates_are_ignored(self):
        before = self.viewer.selected_index
        self.viewer._on_motion(SimpleNamespace(inaxes=None, xdata=None, ydata=None))
        self.assertFalse(self.viewer.update(np.nan, .5))
        self.assertEqual(self.viewer.selected_index, before)

    def test_resize_rebuilds_background(self):
        self.figure.canvas.draw()
        self.viewer._on_resize(None)
        self.assertIsNone(self.viewer._background)
        self.figure.canvas.draw()
        if self.figure.canvas.supports_blit:
            self.assertIsNotNone(self.viewer._background)

    def test_export_then_hover_rebuilds_background(self):
        def raise_callback_error(error):
            raise error

        self.figure.canvas.callbacks.exception_handler = raise_callback_error
        self.figure.canvas.draw()
        # Fix the layout while comparing blitted and fully redrawn pixels.
        self.figure.set_layout_engine(None)
        for format in ("pdf", "png"):
            with self.subTest(format=format):
                output = io.BytesIO()
                self.figure.savefig(output, format=format)
                self.assertGreater(output.tell(), 1000)
                self.assertIsNone(self.viewer._background)
                self.viewer.update(self.data["x"][0, 0], self.data["mu"][0, 0])
                self.figure.canvas.draw()
                self.viewer.update(self.data["x"][-1, -1], self.data["mu"][-1, -1])
                blitted = np.asarray(self.figure.canvas.buffer_rgba()).copy()
                self.figure.canvas.draw()
                redrawn = np.asarray(self.figure.canvas.buffer_rgba())
                np.testing.assert_array_equal(blitted, redrawn)

    def test_lobe_selection_covers_expanded_cropped_and_negative_ranges(self):
        for lower, upper, expected in (
                (-.7, 5., [1, 2, 3, 4, 5]), (2.2, 4.8, [3, 4, 5]),
                (2., 3., [3]), (-3., -1., []), (.2, .8, [1]), (.8, 1.2, [1, 2])):
            with self.subTest(lower=lower, upper=upper):
                self.assertEqual(list(figures.lobe_occupations(lower, upper)), expected)
        for lower, upper in ((1., 1.), (2., 1.), (np.nan, 2.), (0., np.inf)):
            with self.assertRaises(ValueError):
                figures.lobe_occupations(lower, upper)

    def test_cropped_lobes_keep_their_correct_occupations_and_labels(self):
        with patch.object(figures, "MUMIN", 2.2), patch.object(figures, "MUMAX", 4.8):
            boundaries = [gs.boundary(n, accuracy=self.accuracy)
                          for n in figures.lobe_occupations()]
            figure = figures.phase_figure(samples=True, boundaries=boundaries)
        ax = figure.axes[0]
        self.assertEqual(ax.get_ylim(), (2.2, 4.8))
        labels = [text for text in ax.texts if text.get_text().startswith("$n=")]
        self.assertEqual([text.get_text() for text in labels], ["$n=3$", "$n=4$", "$n=5$"])
        self.assertTrue(all(2.2 < text.xy[1] < 4.8 for text in labels))
        self.assertFalse(any(text.get_text().startswith("Vacuum") for text in ax.texts))
        self.assertFalse(any(text.get_text().isdigit() for text in ax.texts))
        self.assertEqual([round(float(line.get_ydata().max())) for line in ax.lines[:3]], [3, 4, 5])

    def test_partial_lobes_keep_selected_explorer_range(self):
        for lower, upper in ((2.2, 4.8), (-.4, 5.5), (.2, .8)):
            with self.subTest(lower=lower, upper=upper):
                boundaries = [gs.boundary(n, accuracy=self.accuracy)
                              for n in figures.lobe_occupations(lower, upper)]
                with patch.multiple(explorer, MUMIN=lower, MUMAX=upper, XMAX=.325):
                    figure = explorer_figure(self.data, boundaries)
                ax = figure._ground_state_explorer.map_ax
                figure.canvas.draw()
                self.assertEqual(ax.get_ylim(), (lower, upper))
                self.assertEqual(ax.get_xlim(), (0., .325))
                self.assertFalse(ax.get_autoscaley_on())
                self.assertTrue(all(line.get_clip_on() for line in ax.lines))
                plt.close(figure)

    def test_negative_range_has_no_positive_occupation_labels(self):
        with patch.object(figures, "MUMIN", -3.), patch.object(figures, "MUMAX", -1.):
            figure = figures.phase_figure(samples=True, boundaries=())
        ax = figure.axes[0]
        self.assertEqual(ax.get_ylim(), (-3., -1.))
        self.assertFalse(any(text.get_text().startswith("$n=") for text in ax.texts))
        self.assertFalse(any(text.get_text() == "SF" for text in ax.texts))
        self.assertTrue(all(-3 <= tick <= -1 for tick in ax.get_yticks()))

    def test_density_boundary_colours_use_the_actual_occupations(self):
        with patch.object(figures, "MUMIN", 3.2), patch.object(figures, "MUMAX", 4.8):
            boundaries = [gs.boundary(n, accuracy=self.accuracy) for n in (4, 5)]
            figure = figures.phase_figure(np.full((3, 3), 5.), density=True, boundaries=boundaries)
        self.assertEqual([line.get_color() for line in figure.axes[0].lines[:2]], ["white", "white"])

    def test_density_lines_use_only_quarters_and_label_actual_right_intersections(self):
        from matplotlib.collections import LineCollection

        x = np.array([0., figures.XMAX])
        contours = [(.1, x, np.array([.2, .3])),
                    (.25, x, np.array([.4, .5])),
                    (.5, x, np.array([.6, .7])),
                    (1., np.array([0., .8*figures.XMAX]), np.array([1., figures.MUMAX]))]
        figure = figures.phase_figure(np.zeros((3, 3)), contours, boundaries=())
        ax = figure.axes[0]
        lines = [artist for artist in ax.collections if isinstance(artist, LineCollection)]
        self.assertEqual(len(lines), 3)
        labels = [text.get_text() for text in ax.texts]
        self.assertIn("0.5", labels)
        self.assertNotIn("1", labels)
        self.assertNotIn("0.25", labels)

    def test_empty_contours_have_no_density_curve_key(self):
        figure = figures.phase_figure(np.zeros((3, 3)), (), boundaries=())
        self.assertFalse(any(text.get_text() == "Density level curves" for text in figure.texts))

    def test_density_map_uses_density_and_its_own_scale(self):
        figure = figures.phase_figure(self.data["rho0"], density=True, boundaries=self.boundaries)
        image = figure.axes[0].images[0]
        np.testing.assert_array_equal(image.get_array(), self.data["rho0"])
        self.assertAlmostEqual(image.norm.vmax, float(self.data["rho0"].max()))
        self.assertIn(r"$\rho_0$", [text.get_text() for text in figure.texts])
        self.assertNotIn("Density level curves", [text.get_text() for text in figure.texts])


if __name__ == "__main__":
    unittest.main()
