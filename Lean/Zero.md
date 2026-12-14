# Response at zero source for a simple atomic ground state

`Gutzwiller.Zero.simple_limit` checks the particle and hole expression in the lemma “Response at α = 0”. Suppose J > 0 and μ − J is outside the nonnegative integers. For a response f selected from actual minimizers of the linear problem it proves

```text
lim f(r)/r = J(n+1)/(V(n+1)−V(n)) + Jn/(V(n−1)−V(n)),   r → 0⁺.
```

Here n is the nonnegative ceiling of μ − J. At n = 0 the second term is defined as zero.

## Checked argument

1. `isolation` gives a uniform positive atomic gap. Testing the perturbed energy on the number state and using monotonicity of f shows that the probability outside n tends to zero.
2. `row` multiplies the Jacobi recurrence by the conjugate central coefficient and takes real parts. This permits an arbitrary complex phase at each source. `particle_limit` and `hole_limit` give the first-order changes of the adjacent components relative to the central coefficient.
3. `energy_shift` uses the central recurrence to identify the limit of (V(n) + Jr² − L(r))/(Jr²).
4. `comparison` evaluates the energy at qr on the actual minimizer at r. Two choices, 0 < q < 1 and q > 1, bound f(r)/r by secants. Letting q tend to one gives the same limit as the normalized energy shift.

The hypothesis `Envelope.Family J μ (Attainment.L J μ) f` records the variational lower bound and selection from minimizing states. The proof uses no differentiability of the eigenvectors or perturbation expansion. [Model.lean](Model.lean) proves `family` for the actual response. [Ties.lean](Ties.lean) treats atomic ties.

## Verification

With Lean and Mathlib 4.24.0 and the compiled `Attainment`, `Euler`, and `Envelope` modules and dependencies on `LEAN_PATH`, run `lean Zero.lean`.
