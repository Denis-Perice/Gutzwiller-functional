"""Focused checks for the unit-interaction (J,mu) convention.

From NUMERICS: python -B -m unittest discover -s tests -v.
No random samples, production grids, figures, or output files are generated.
"""

import unittest
from unittest.mock import patch

import numpy as np

import ground_state as gs
from settings import Accuracy, density_levels


class ContourAccuracy(Accuracy):
    cutoff = property(lambda self: 8)
    tolerance = property(lambda self: 1e-8)
    contour_points = property(lambda self: 6)


class GroundStateConventionTests(unittest.TestCase):
    accuracy = Accuracy(1.0)

    def test_potential_and_direct_hamiltonian(self):
        np.testing.assert_allclose(
            gs.V(np.arange(4), 0.25, 0.75), [0.0, -0.5, 0.0, 1.5]
        )
        cutoff = 12
        occupations = np.arange(cutoff + 1)
        for x, mu, alpha in [(0.07, 0.5, 0.0), (0.2, 1.3, 0.4), (3.0, 0.5, 1.7)]:
            with self.subTest(x=x, mu=mu, alpha=alpha):
                diagonal = occupations * ((occupations - 1) / 2 + x - mu)
                off_diagonal = -x * alpha * np.sqrt(occupations[1:])
                hamiltonian = (
                    np.diag(diagonal)
                    + np.diag(off_diagonal, 1)
                    + np.diag(off_diagonal, -1)
                )
                expected = np.linalg.eigvalsh(hamiltonian)[0]
                eigenvalue, vector = gs.ground_state(x, mu, alpha, cutoff=cutoff, accuracy=self.accuracy)
                self.assertAlmostEqual(float(eigenvalue), expected, places=11)
                self.assertAlmostEqual(float(np.vdot(vector, vector)), 1.0, places=13)
                np.testing.assert_allclose(
                    hamiltonian @ vector, eigenvalue * vector, atol=2e-11, rtol=2e-11
                )

    def test_broadcasting_preserves_parameter_meanings(self):
        x = np.array([[0.05], [0.3]])
        mu = np.array([[0.5, 1.3, 2.5]])
        eigenvalues, vectors = gs.ground_state(x, mu, 0.23, cutoff=12, accuracy=self.accuracy)
        self.assertEqual(eigenvalues.shape, (2, 3))
        self.assertEqual(vectors.shape, (2, 3, 13))
        for row in range(2):
            for column in range(3):
                scalar_energy, _ = gs.ground_state(
                    x[row, 0], mu[0, column], 0.23, cutoff=12, accuracy=self.accuracy
                )
                self.assertAlmostEqual(
                    float(eigenvalues[row, column]), float(scalar_energy), places=12
                )
        m, density, reduced_energy = gs.response(x, mu, 0.23, cutoff=12, accuracy=self.accuracy)
        self.assertEqual(m.shape, (2, 3))
        self.assertEqual(density.shape, (2, 3))
        np.testing.assert_allclose(reduced_energy, eigenvalues + x * 0.23**2)

    def test_mott_occupations_and_energies(self):
        x = np.array([0.02, 0.02, 0.02])
        mu = np.array([0.5, 1.5, 2.5])
        occupation = np.array([1.0, 2.0, 3.0])
        alpha, density, energy = gs.equilibrium(x, mu, accuracy=self.accuracy)
        np.testing.assert_array_equal(alpha, 0.0)
        np.testing.assert_array_equal(density, occupation)
        expected = occupation * ((occupation - 1) / 2 + x - mu)
        np.testing.assert_allclose(energy, expected, atol=1e-12)

    def test_vacuum_boundary_and_degenerate_superfluid(self):
        for mu in (-0.2, 0.):
            with self.subTest(mu=mu):
                alpha, density, energy = gs.equilibrium(0.1, mu, accuracy=self.accuracy)
                self.assertEqual(float(alpha), 0.0)
                self.assertEqual(float(density), 0.0)
                self.assertEqual(float(energy), 0.0)
        for x, mu in [(0.1, 0.05), (0.02, 0.02), (0.02, 1.02), (0.18, 0.5)]:
            with self.subTest(x=x, mu=mu):
                alpha, density, energy = gs.equilibrium(x, mu, accuracy=self.accuracy)
                self.assertGreater(float(alpha), 0.0)
                self.assertGreater(float(density), 0.0)
                m, _, reduced_energy = gs.response(x, mu, alpha, accuracy=self.accuracy)
                self.assertAlmostEqual(float(m), float(alpha), delta=2e-9)
                self.assertAlmostEqual(float(reduced_energy), float(energy), delta=2e-10)
        alpha, _, _ = gs.equilibrium(1 / 6, 0.5, accuracy=self.accuracy)
        self.assertEqual(float(alpha), 0.0)

    def test_zero_source_susceptibility_and_small_source(self):
        x = np.array([0.1, 0.1, 0.02, 0.1])
        mu = x + np.array([0.5, 1.5, 2.5, -0.5])
        expected = np.array([0.6, 1.0, 0.28, 0.2])
        np.testing.assert_allclose(gs.zero_source_susceptibility(x, mu), expected)
        np.testing.assert_allclose(gs.susceptibility(x, mu, 0.0, accuracy=self.accuracy), expected)
        np.testing.assert_allclose(
            gs.susceptibility(x, mu, 1e-5, accuracy=self.accuracy), expected, rtol=2e-7, atol=1e-10
        )
        self.assertTrue(np.all(np.isinf(
            gs.zero_source_susceptibility(0.1, 0.1 + np.arange(3))
        )))

    def test_equilibrium_susceptibility_on_horizontal_line(self):
        x = np.array([0.02, 0.1, 1 / 6, 0.2, 1.0, 3.0])
        alpha, _, _ = gs.equilibrium(x, 0.5, accuracy=self.accuracy)
        chi = gs.susceptibility(x, 0.5, alpha, accuracy=self.accuracy)
        expected = np.ones_like(x)
        mott = x <= 1/6
        expected[mott] = x[mott] * (2/(.5+x[mott]) + 1/(.5-x[mott]))
        np.testing.assert_allclose(chi, expected, atol=2e-9, rtol=2e-9)

    def test_analytic_mott_boundaries(self):
        for occupation in range(1, 6):
            with self.subTest(occupation=occupation):
                x, mu = gs.boundary(occupation, accuracy=self.accuracy)
                residual = (
                    (occupation - mu) * (mu - occupation + 1) - x * (2*occupation - mu)
                )
                np.testing.assert_allclose(residual, 0.0, atol=2e-13)
                np.testing.assert_allclose(x[[0, -1]], 0.0, atol=2e-14)
                np.testing.assert_allclose(
                    np.sort(mu[[0, -1]]), [occupation - 1, occupation], atol=2e-13
                )
                tip_index = np.argmax(x)
                expected_x = (np.sqrt(occupation + 1) - np.sqrt(occupation))**2
                expected_mu = occupation - .5 + expected_x/2
                self.assertAlmostEqual(float(x[tip_index]), expected_x, places=12)
                self.assertAlmostEqual(float(mu[tip_index]), expected_mu, places=11)

    def test_fixed_mu_atomic_endpoint(self):
        x = np.array([0., 1e-6])
        for k in (0, 1, 2):
            rho = gs._contour_edge_density(x, k, 10, self.accuracy, False)
            np.testing.assert_allclose(rho, k + k/(2*(k+1)), atol=5e-6)

    def test_precision_controls_resolution_and_convergence(self):
        coarse, normal, fine = [Accuracy(value) for value in (0.25, 1.0, 2.0)]
        self.assertLess(coarse.cutoff, normal.cutoff)
        self.assertLess(normal.cutoff, fine.cutoff)
        self.assertGreater(coarse.tolerance, normal.tolerance)
        self.assertGreater(normal.tolerance, fine.tolerance)
        self.assertLess(coarse.bisection_steps, fine.bisection_steps)
        self.assertLess(coarse.boundary_points, fine.boundary_points)
        self.assertLess(coarse.count(100), fine.count(100))
        self.assertGreater(coarse.contour_offset, fine.contour_offset)
        energy_coarse, vector_coarse = gs.ground_state(3.0, 0.5, 1.7, accuracy=coarse)
        energy_fine, vector_fine = gs.ground_state(3.0, 0.5, 1.7, accuracy=fine)
        self.assertEqual(vector_coarse.shape, (coarse.cutoff + 1,))
        self.assertEqual(vector_fine.shape, (fine.cutoff + 1,))
        self.assertAlmostEqual(float(energy_coarse), float(energy_fine), delta=1e-3)
        for bad in (0, -1, float("inf"), float("nan"), True):
            with self.subTest(precision=bad):
                with self.assertRaises(ValueError):
                    Accuracy(bad)

    def test_cutoff_convergence_through_extended_horizontal_range(self):
        x = np.array([0.02, 0.175, 0.325, 1.0, 3.0])
        mu = np.array([0.5, 0.5, 2.9, 0.5, 0.5])
        normal = gs.equilibrium(x, mu, cutoff=20, accuracy=self.accuracy)
        larger = gs.equilibrium(x, mu, cutoff=28, accuracy=self.accuracy)
        for name, first, second in zip(("alpha", "density", "energy"), normal, larger):
            with self.subTest(quantity=name):
                np.testing.assert_allclose(first, second, rtol=1e-8, atol=1e-8)


class DensityContourTests(unittest.TestCase):
    accuracy = ContourAccuracy(.1)

    def assert_visible_density_curves(self, curves, lower, upper, xmax, cutoff=None):
        xx, mm, levels = [], [], []
        for level, x, mu in curves:
            self.assertGreater(level, 0)
            self.assertEqual(level * 4, round(level * 4))
            self.assertGreaterEqual(x.size, 2)
            self.assertTrue(np.all(np.diff(x) > 0))
            self.assertTrue(np.all((x >= 0) & (x <= xmax)))
            self.assertTrue(np.all((mu >= lower) & (mu <= upper)))
            positive = x > 0
            xx.extend(x[positive])
            mm.extend(mu[positive])
            levels.extend(np.full(np.count_nonzero(positive), level))
        if xx:
            rho = gs.equilibrium(xx, mm, cutoff, accuracy=self.accuracy)[1]
            np.testing.assert_allclose(rho, levels, atol=2e-5, rtol=0)

    def test_quarter_candidates_extend_with_viewport(self):
        candidates = np.asarray(density_levels(.5, 4.5))
        np.testing.assert_array_equal(candidates * 4, np.arange(1, candidates.size + 1))
        self.assertGreater(candidates.max(), 4)
        self.assertEqual(density_levels(.2, -1.), ())

    @patch.multiple(gs, MUMIN=-.4, MUMAX=4.5)
    def test_extended_quarter_curves_and_analytic_endpoints(self):
        curves = gs.density_contours(.5, accuracy=self.accuracy)
        self.assertTrue(any(level > 4 for level, _, _ in curves))
        self.assert_visible_density_curves(curves, -.4, 4.5, .5)
        for level in (.25, .5, .75, 1.25):
            curve = next(item for item in curves if item[0] == level)
            self.assertEqual(curve[1][0], 0.)
            self.assertEqual(curve[2][0], np.floor(level))
        for level in (1., 2., 3., 4.):
            curve = next(item for item in curves if item[0] == level)
            tip = 1 / (2*level + 1 + 2*np.sqrt(level*(level+1)))
            self.assertEqual(curve[1][0], tip)
            self.assertEqual(curve[2][0], level - .5 + tip/2)

    @patch.multiple(gs, MUMIN=2.2, MUMAX=2.8)
    def test_cropped_window_solves_only_inside_viewport(self):
        solve = gs.equilibrium

        def checked(x, mu, *args, **kwargs):
            self.assertTrue(np.all((np.asarray(mu) >= 2.2) & (np.asarray(mu) <= 2.8)))
            return solve(x, mu, *args, **kwargs)

        with patch.object(gs, "equilibrium", side_effect=checked):
            curves = gs.density_contours(.3, cutoff=4, accuracy=self.accuracy)
        self.assertTrue(curves)
        self.assert_visible_density_curves(curves, 2.2, 2.8, .3, cutoff=4)

    @patch.multiple(gs, MUMIN=.925, MUMAX=.929)
    def test_visible_segments_can_leave_and_reenter_window(self):
        curves = gs.density_contours(.5, cutoff=4, accuracy=self.accuracy)
        target = [item for item in curves if item[0] == 1.25]
        self.assertEqual(len(target), 2)
        self.assertLess(target[0][1][-1], target[1][1][0])
        self.assert_visible_density_curves(target, .925, .929, .5, cutoff=4)
        self.assertTrue(any(np.any(mu == .925) for _, _, mu in target))
        self.assertTrue(any(np.any(mu == .929) for _, _, mu in target))

    @patch.multiple(gs, MUMIN=.95, MUMAX=.951)
    def test_thin_window_crossed_between_both_invisible_samples(self):
        class SparseAccuracy(ContourAccuracy):
            contour_points = property(lambda self: 2)
        curves = gs.density_contours(.3, accuracy=SparseAccuracy(.1))
        target = [item for item in curves if item[0] == 1.25]
        self.assertTrue(target)
        self.assert_visible_density_curves(target, .95, .951, .3)
        np.testing.assert_allclose(np.sort(target[0][2][[0, -1]]), [.95, .951], atol=0, rtol=0)
        self.assertGreater(target[0][1][0], .001)
        self.assertLess(target[0][1][-1], .3)

    @patch.multiple(gs, MUMIN=-2., MUMAX=-1.)
    def test_wholly_vacuum_window_needs_no_equilibrium(self):
        with patch.object(gs, "equilibrium", side_effect=AssertionError("vacuum needs no solves")):
            self.assertEqual(gs.density_contours(.2, accuracy=self.accuracy), [])

    @patch.multiple(gs, MUMIN=-.2, MUMAX=1.8)
    def test_small_xmax_skips_integer_curves_before_their_tips(self):
        curves = gs.density_contours(.01, cutoff=3, accuracy=self.accuracy)
        self.assertTrue(curves)
        self.assertTrue(all(not level.is_integer() for level, _, _ in curves))
        self.assert_visible_density_curves(curves, -.2, 1.8, .01, cutoff=3)


if __name__ == "__main__":
    unittest.main()
