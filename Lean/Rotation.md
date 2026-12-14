# Signed rotation for the two occupation modes

This module implements the basis change in the proof of the strict
correlation inequality, from `eq:def-c` through
`eq:ground-rotated-hamiltonian-zero`. It uses Lean 4.24.0 and mathlib
v4.24.0. Compile `Beam.lean`, `Tensor.lean`, `Correlation.lean` and
`Phase.lean` first. With their compiled modules and mathlib on the Lean
search path, run `lean Rotation.lean`.

## Main declaration

In namespace `Gutzwiller.Signed`, the exported construction has type

```lean
def rotation (J μ α E : ℝ) :
    Tensor.Rotation (siteDiagonal J μ α E) (J*α)
      (Correlation.K (Correlation.diagonal J μ α E) (J*α))
      Correlation.destroy Correlation.create
```

Here `siteDiagonal J μ α E n` is `Phase.V J μ n + J*α^2 - E`. All four real
parameters are arbitrary. No eigenstate, positivity, spectral gap or
semigroup hypothesis enters this construction.

* `rotation_apply` identifies the underlying Hilbert isometry with
  `fun u => sign (Beam.V u)` on coefficients.
* `rotation_onto` proves surjectivity. Apply the signs first and the
  real Hadamard transform second to invert the map.
* `rotation_operator` gives the Hamiltonian identity for all real
  coefficient arrays, even when the result does not lie in the Hilbert
  space. The `operator` field specializes it to square-summable inputs
  whose image is square-summable.

## Sign convention

The real transform first uses the sum and difference modes
$b=(a_1+a_2)/\sqrt2$ and $d=(a_1-a_2)/\sqrt2$. The paper uses $c=-i d$.
The signed real representation multiplies relative occupation $m$
by $s_m=(-1)^{m(m+1)/2}$, with sequence $1,-1,-1,1,1,\ldots$.
This agrees with the rotated coefficients for a symmetric real input,
and with those of $-i$ times an antisymmetric real input.

A symmetric input has zero coefficients at odd relative occupations.
For a nonzero even index $m$, the equality $s_{m-1}=s_m$ gives the
annihilation law. The equality $s_{m+1}=-s_m$ gives the opposite
creation sign. At zero occupation the missing lower neighbour has
zero weight. These are `BeamData.down` and `BeamData.up`.

## Interaction and hopping

`BeamData.imbalance_map` transforms the occupation difference into the
exchange $b^*d+d^*b$. The formula in `exchange_sq` keeps both returning
paths, whose total weight is $2nm+n+m$, and both transfers of two particles.
The weights include the exact square roots for all occupations, with zero
terms at the ends. Each transfer reverses the sign because $s_{m+2}=-s_m$.
The hopping source leaves $m$ unchanged. Together these calculations give
the signed matrix in `Correlation.K` with its exact diagonal and factors.

The generic constructor `BeamData.toRotation` uses only the real
transform, its Hilbert isometry, vacuum, number, parity and four ladder
identities. The explicit `hadamard` supplies these data from `Beam.lean`.
The decomposition of the quadratic form on unbounded domains is separate
from the coefficient identities here.
