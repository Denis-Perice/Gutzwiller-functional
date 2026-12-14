# Coherent-state limit

This module proves Proposition 2(a), `item:model-coherent-limit`, for complex
minimizers of the full Gutzwiller functional. It uses Lean 4.24.0 and
mathlib v4.24.0. Compile `Boundary.lean` and `Paper.lean`
and their dependencies first. With the compiled modules on the Lean
search path, run `lean CoherentLimit.lean`.

## Statements

`Gutzwiller.CoherentLimit.coherent_limit` fixes $\mu>0$ and allows any
family of hoppings tending to infinity along a countably generated
filter. The states need only be minimizers eventually. Its conclusion
`Limits` includes

* squared $\ell^2$ distance from the occupation moduli to the amplitudes
  $e^{-\mu/2}(\sqrt{\mu})^n/\sqrt{n!}$ tending to zero, with the
  normalization proved in [Coherent.state_apply](Coherent.lean),
* density tending to $\mu$, order-parameter modulus tending to $\sqrt\mu$
  and condensate fraction tending to one,
* second occupation moment tending to $\mu^2+\mu$, kinetic energy
  $J(\rho-|\alpha|^2)$ tending to zero, and minimum energy tending to
  $-\mu^2/2$.

`Gutzwiller.CoherentLimit.aligned_limit` proves convergence of the
complex vectors after multiplication by $a_i b_i^n$ with $|a_i|=|b_i|=1$.
These are one global phase and one number rotation for each state.

## Argument

The coherent comparison gives $\rho-|\alpha|^2\leq(4\mu+1)/(8J)$.
The identity for the moduli of a minimizer bounds each squared
annihilation residual by this defect. The uniform second-moment estimate
and occupation-space compactness therefore give a normalized limit whose
occupation probabilities satisfy the Poisson recursion. The lower
semicontinuity of the second moment and the same comparison force the
Poisson mean to equal $\mu$. The upper bound is then attained in the
limit. This gives convergence of the second moment and makes the kinetic
energy tend to zero.

The modulus also minimizes the nonlinear functional by `modulus_minimizes`.
Theorem 1(a), in the form `all_minimizers`, supplies both phases for
`aligned_limit`. The argument for the occupation moduli is independent of
uniqueness.
