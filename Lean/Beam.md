# Real two-mode transform

`Beam.lean` uses Lean 4.24.0, matching Mathlib and the project's compiled `Tensor` module. With them on `LEAN_PATH`, run `lean Beam.lean`.

## Checked construction

- `row` applies the sum and difference annihilators at the vacuum with one inverse square root per step. The resulting real transform `V` acts on arbitrary sequences on ℕ × ℕ. Each output coordinate uses only finitely many inputs.
- `sum_low`, `diff_low`, `sum_high` and `diff_high` intertwine the annihilation and creation operators. The creation laws follow from the canonical commutators, including the zero occupations.
- `involution`, `parity` and `number` prove that the transform squares to the identity, converts exchange to parity of the second mode, and preserves total occupation.
- `mass_preserved` proves that every finite sector preserves its squared norm. The sum of the two lowered squared norms on sector N is (N+1) times the squared norm on sector N+1. Reindexing by total occupation then gives the isometric involution `B` on all real ℓ².

This module constructs the real Hadamard transform. The additional occupation-dependent signs needed by the paper’s convention for the relative mode and the conjugation of the Hamiltonian belong to the separate rotation argument.
