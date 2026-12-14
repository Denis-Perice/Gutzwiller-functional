# Low-density limit for ground states

The namespace `Gutzwiller.Low` proves Proposition 2(c) directly for minimizers of `State.energy` on the infinite occupation space. For $J>0$ and $\mu\downarrow0$, the four limits are
$$
\varphi_0\to |0\rangle \quad\text{in }\ell^2,\qquad
\alpha_0\to0,\qquad \rho_0\to0,\qquad \frac{\alpha_0^2}{\rho_0}\to1.
$$

- `attained` constructs a nonnegative minimizing family realizing all four limits. Its only hypothesis is $J>0$.
- `low_density_limits` applies to every choice of complex minimizers near the endpoint. The vacuum limit holds for the moduli and for the complex states after a global phase choice, even after applying the number operator.
- `joint_limit` also allows $J_i\to J>0$ while $\mu_i\to0$ through positive values. `vacuum_limit` permits $\mu_i$ of either sign for the state and moments.

## Argument

Write $q=\langle N^2\rangle$, $\rho=\langle N\rangle$ and $\alpha=|\langle a\rangle|$. Comparison with the coherent trial state gives
$$
J(\rho-\alpha^2)+\frac{q-\rho}{2}\le\mu\rho-\frac{\mu^2}{2}.
$$
Theorem 1(c) identifies the minimizer at $\mu=0$ as the vacuum, up to phase.
[Boundary.atomic_observables](Boundary.lean) combines this fact with compactness
and lower semicontinuity. It yields the limits of the field, both moments and
the modulus of the vacuum coefficient. The resulting number-state convergence
is the same as in Proposition 2(b).

For $\mu>0$, the same comparison gives
$$
\rho\ge\frac{\mu}{2}>0,\qquad
0\le 1-\frac{\alpha^2}{\rho}\le\frac{\mu}{J}.
$$
This proves the fraction limit independently of the choice of minimizers. The proof uses the phase classification established in [Paper.lean](Paper.lean) and the nonnegativity of $N(N-1)$.

## Verification

Run `lean Low.lean` with Lean and Mathlib 4.24.0 and the compiled modules `Paper`, `Boundary`, `Density` and their dependencies on `LEAN_PATH`.
