"""Focused checks for the V(n)=U/2*n*(n-1-2*mu) convention.

Run from NUMERICS with: python -B -m unittest -v test_ground_state.py
No random samples, production grids, figures, or output files are generated.
"""

import unittest

import numpy as np

import ground_state as gs
from settings import Accuracy


class GroundStateConventionTests(unittest.TestCase):
    accuracy = Accuracy(1.0)

    def test_potential_and_direct_hamiltonian(self):
        np.testing.assert_allclose(
            gs.V(np.arange(4), 2.0, 0.5), [0.0, -1.0, 0.0, 3.0]
        )
        cutoff = 12
        occupations = np.arange(cutoff + 1)
        for x, mu, alpha in [(0.07, 0.5, 0.0), (0.2, 1.3, 0.4), (3.0, 0.5, 1.7)]:
            with self.subTest(x=x, mu=mu, alpha=alpha):
                diagonal = occupations * (occupations - 1 - 2 * mu) / (2 * x)
                off_diagonal = -alpha * np.sqrt(occupations[1:])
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
        np.testing.assert_allclose(reduced_energy, eigenvalues + 0.23**2)

    def test_mott_occupations_and_energies(self):
        x = np.array([0.02, 0.02, 0.02])
        mu = np.array([0.5, 1.5, 2.5])
        occupation = np.array([1.0, 2.0, 3.0])
        alpha, density, energy = gs.equilibrium(x, mu, accuracy=self.accuracy)
        np.testing.assert_array_equal(alpha, 0.0)
        np.testing.assert_array_equal(density, occupation)
        expected = occupation * (occupation - 1 - 2 * mu) / (2 * x)
        np.testing.assert_allclose(energy, expected, atol=1e-12)

    def test_vacuum_boundary_and_degenerate_superfluid(self):
        for mu in (-0.2, -0.1):
            with self.subTest(mu=mu):
                alpha, density, energy = gs.equilibrium(0.1, mu, accuracy=self.accuracy)
                self.assertEqual(float(alpha), 0.0)
                self.assertEqual(float(density), 0.0)
                self.assertEqual(float(energy), 0.0)
        for x, mu in [(0.1, -0.05), (0.02, 0.0), (0.02, 1.0), (0.18, 0.5)]:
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
        mu = np.array([0.5, 1.5, 2.5, -0.5])
        expected = np.array([0.6, 1.0, 0.28, 0.2])
        np.testing.assert_allclose(gs.zero_source_susceptibility(x, mu), expected)
        np.testing.assert_allclose(gs.susceptibility(x, mu, 0.0, accuracy=self.accuracy), expected)
        np.testing.assert_allclose(
            gs.susceptibility(x, mu, 1e-5, accuracy=self.accuracy), expected, rtol=2e-7, atol=1e-10
        )
        self.assertTrue(np.all(np.isinf(
            gs.zero_source_susceptibility(0.1, np.array([0.0, 1.0, 2.0]))
        )))

    def test_equilibrium_susceptibility_on_horizontal_line(self):
        x = np.array([0.02, 0.1, 1 / 6, 0.2, 1.0, 3.0])
        alpha, _, _ = gs.equilibrium(x, 0.5, accuracy=self.accuracy)
        chi = gs.susceptibility(x, 0.5, alpha, accuracy=self.accuracy)
        np.testing.assert_allclose(chi, np.minimum(6 * x, 1.0), atol=2e-9, rtol=2e-9)

    def test_analytic_mott_boundaries(self):
        for occupation in range(1, 6):
            with self.subTest(occupation=occupation):
                x, mu = gs.boundary(occupation, accuracy=self.accuracy)
                residual = (
                    (occupation - mu) * (mu - occupation + 1) - x * (mu + 1)
                )
                np.testing.assert_allclose(residual, 0.0, atol=2e-13)
                np.testing.assert_allclose(x[[0, -1]], 0.0, atol=2e-14)
                np.testing.assert_allclose(
                    np.sort(mu[[0, -1]]), [occupation - 1, occupation], atol=2e-13
                )
                tip_index = np.argmax(x)
                expected_x = (np.sqrt(occupation + 1) - np.sqrt(occupation))**2
                expected_mu = np.sqrt(occupation * (occupation + 1)) - 1
                self.assertAlmostEqual(float(x[tip_index]), expected_x, places=12)
                self.assertAlmostEqual(float(mu[tip_index]), expected_mu, places=11)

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


if __name__ == "__main__":
    unittest.main()
