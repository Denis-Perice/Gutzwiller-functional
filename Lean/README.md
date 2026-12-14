# Gutzwiller ground states in Lean

This project formalizes Theorem 1 and Proposition 2 of *On the Gutzwiller mean-field functional for the Bose–Hubbard model I: ground states* in units $U=1$. The files use the namespace `Gutzwiller`.

[Occupation.lean](Occupation.lean) defines a `State` by its complex coefficients on all of $\mathbb N$, with unit mass and finite second occupation moment. Write $\alpha=\langle u,au\rangle$. The fields `u.field` and `u.radius` denote $\alpha$ and $|\alpha|$. For the nonnegative minimizer they agree after coercion to $\mathbb C$. The energy is the full infinite sum $\langle V(\mathcal N)\rangle-J|\alpha|^2$.

## From the paper to the proofs

| Item | Lean declarations | Conclusion |
|---|---|---|
| 1(a) | [canonical, phase_orbit](Paper.lean) | A unique nonnegative minimizer. Two independent real angles give exactly all complex minimizers. |
| 1(b) | [Spectral.domain_iff, Spectral.eigen_iff, Spectral.ground_eq](Spectral.lean), [linear_response](LinearResponse.lean), [convexity, scalar_identities, self_consistency](Paper.lean) | Operator domain, ground energy, unique scalar minimizer, strict convexity in the squared source and all three identities. |
| 1(c) | [insulating_states, superfluid_state](Paper.lean), [Phase.Jc](Phase.lean) | Vacuum, number state including equality at the boundary, strict positivity and the exact factorial bound for every $n\geq0$. |
| 1(d) | [monotone_iteration](Paper.lean) | Monotone convergence from every strictly positive initial value. |
| 1(e) | [SmoothEnergy.critical_exponent, SmoothEnergy.transverse_exponent](SmoothEnergy.lean) | Positive fourth derivative, the stated prefactor at fixed $\mu$ and both orientations of a transverse crossing at positive hopping and positive $\mu$. |
| 2(a) | [Coherent.state_apply](Coherent.lean), [CoherentLimit.coherent_limit, CoherentLimit.aligned_limit](CoherentLimit.lean) | The normalized coherent state at amplitude $\sqrt\mu$, the three observable limits and phase alignment for complex minimizers. |
| 2(b) | [mott_limit](Results.lean), [atomic_ray_limit](AtomicRay.lean) | The positive-hopping limit holds jointly in both parameters. At $J\downarrow0$, the four limits hold for $0<s_0\leq2$ and $-n\leq s_n\leq n+2$ for $n\geq1$. |
| 2(c) | [Low.low_density_limits, Low.attained](Low.lean) | Vacuum convergence as $\mu\downarrow0$ and condensate fraction tending to one. |
| 2(d) | [High.high_density](High.lean) | $\alpha_0\sim\sqrt\mu$, $\rho_0\sim\mu$, weak convergence to zero and condensate fraction tending to one. |

For complex families the strong limits use moduli or aligned phases. The squared $\ell^2$ distance is a sum of squares. Weak convergence tests against every square-summable complex sequence. The hypotheses on an eventually minimizing family allow any choice of minimizers. [Attainment.ground_state](Attainment.lean) and [canonical](Paper.lean) supply existence and the paper’s representative.

## Reading the argument

1. [Compactness](Compactness.md), [Coercivity](Coercivity.md) and [Attainment](Attainment.lean) give the variational minima. [Euler](Euler.md) derives the Jacobi equation by complex variations. [Spectral](Spectral.lean) proves that the Rayleigh minimum equals the bottom of the real spectrum on complex $\ell^2$. The resolvent is defined by a bounded inverse of the shifted matrix on $D(\mathcal N^2)$. The proof uses a closed range estimate and tests orthogonality against the number vectors. A general spectral theorem and a separate treatment of nonreal energies are outside this argument.
2. [Phase](Phase.md), [Zero](Zero.md) and [Ties](Ties.lean) give the zero-source criteria. At a degenerate occupation, [Convexity.m](Convexity.lean) uses the right limit $\sqrt{\mu-J+1}/2$. The auxiliary function `response` uses an arbitrary linear minimizer at the tie. Only its values for positive sources enter the iteration.
3. [Beam](Beam.md), [Rotation](Rotation.md), [Tensor](Tensor.md) and [Decomposition](Decomposition.md) construct the two-mode transform and its form identity. [Correlation](Correlation.md), [Regularity](Regularity.md) and [Differentiability](Differentiability.md) give the strict susceptibility inequality. [Paper.strict_decay](Paper.lean) supplies this input to [MainTheorem](MainTheorem.lean). [FixedPoint](FixedPoint.lean), [Representative](Representative.lean) and [MinimizerTail](MinimizerTail.lean) handle selection, phases and occupation decay.
4. [Boundary](Boundary.md) uses compactness to prove that the order parameter tends to zero. [Rays](Rays.md) selects the weights at an atomic degeneracy by direct comparison with two-state trials. [Density](Density.md) separates scalar estimates from the state comparisons in [Low](Low.md) and [High](High.md).
5. [Quartic](Quartic.md) and [Cubic](Cubic.md) compute the coefficient by the occupation recurrence. [Crossing](Crossing.lean) applies the joint cubic law and the boundary limit. [SignedBranch](SignedBranch.lean), [SmoothRoot](SmoothRoot.lean) and [Peano](Peano.lean) identify the coefficient with the ordinary fourth derivative in [SmoothEnergy](SmoothEnergy.lean). Only differentiability at the crossing is needed. The crossing result concerns the positive-$\mu$ lobe boundaries of Section 3.

## Reproducing the verification

From this directory with Lean and Mathlib v4.24.0, use the following commands. The first two prepare a fresh checkout.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the dependencies of the paper-facing results and checks every local proof module, including private lemmas. It fails on missing imports or any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The last command runs the audit separately from the library build. The mathematical verification covers the main results above. It does not certify every intermediate formulation, figure or bibliographic claim in the manuscript.
