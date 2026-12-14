# Limiting rays in Proposition 2(b)

`Gutzwiller.Rays.ray_limits` proves the four sequential limits on $\mu=n+sJ$ as $J\downarrow0$ in `1_Intro.tex`, `item:model-boundary-limit`. The proof corresponds to the two-state calculation in `3_Diagram.tex`. It uses `Phase` and `Tail`.

For $n\ge1$ the allowed slopes are $-n\le s\le n+2$. For $n=0$ they are $0<s\le2$. The upper weight is $p=(n+s)/(2(n+1))$. The lemmas `weight_bounds`, `inverse_slope` and `weight_endpoints` include the pure states and ensure $n+p>0$. The exact critical ratios in `upper_ray` and `lower_ray` imply $J_c(n+sJ)<J$ for $J>0$ with $|sJ|<1$, even on the two tangent rays. `ray_supercritical` also treats $s=0$ at positive integer $n$.

## Hypotheses and proof

Along any positive sequence $J_i\to0$, `Minimizer` assumes normalized, nonnegative real amplitudes with the four convergent series of `Tail.Moments` and minimal energy among such states. `Attainment.ground_state` proves existence. [AtomicRay.lean](AtomicRay.lean) derives the real minimization problem from complex minimizers in `real_minimizer` and applies `ray_limits` in `atomic_ray`. The theorem `Gutzwiller.atomic_ray_limit` gives the joint limit as $J\downarrow0$ for a family of complex minimizers. The proof needs no uniform moment bound or prior convergence.

1. With $q=\langle N^2\rangle$, the cost $G=q-(2n+1)\rho+n(n+1)$ controls both the mass and the first moment outside $\{n,n+1\}$. `leakage` and `edge_error` then control the omitted part of the field.
2. `pair_moments` and `trial_energy` evaluate the two-state trial. Its slope energy exceeds the minimum by exactly $(n+1)(r-p)^2$ at any upper weight $r$. Comparison gives $G=O(J)$ in `ray_gap`. `selection_limit` gives $\psi_{n+1}^2\to p$.
3. `ray_limits` proves that the squared $\ell^2$ distance to $\sqrt{1-p}|n\rangle+\sqrt p|n+1\rangle$ tends to zero. The field, density and condensate fraction tend to $\sqrt{(n+1)p(1-p)}$, $n+p$ and $(n+1)p(1-p)/(n+p)$.

To check the file, run `lean Rays.lean` with Lean 4.24.0 and the compiled project imports and Mathlib on `LEAN_PATH`.
