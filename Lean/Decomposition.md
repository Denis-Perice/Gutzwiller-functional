# Quadratic forms under the two-mode rotation

The theorem `Gutzwiller.Decomposition.physical` proves `Bridge.Decomposes T`
for the shifted one-site diagonal `Regularity.δ J μ L α`. It takes the rotation
`T` from `Tensor.lean`, with the rotated operator `Correlation.K d r`.
The general theorem `decomposes` allows any real one-site diagonal satisfying
$|\delta(n)|\le C(n+1)^2$. The lemma `growth` checks this bound for the
physical diagonal with arbitrary real parameters and arbitrary energy shift.

Only the linear isometry, number identity and operator identity of the
rotation enter the proof. It requires no additional assumptions on its
inverse, the sign of the source, the one-site kernel or the spectrum.

## Proof

Write $W=1+N_1+N_2$, $H$ for the sum of the two one-site operators and
$K$ for the rotated operator.

1. The number identity makes every sector $n+m=k$ invariant. Each sector
   is finite dimensional, so the restriction of the isometry is onto.
   The closed range contains all finitely supported vectors. This proves
   `surjective`. Applying the number identity to $W^{-1}y$ gives
   `inverse_number`. Thus $u=Uz$ in the form domain implies $Wz\in\ell^2$.
2. On each row and column the one-site number weight is bounded by $W$.
   The two terms $a=W^{-1}H_1z$ and $b=W^{-1}H_2z$ belong to $\ell^2$.
   For the diagonal this follows from quadratic growth. For the ladder
   terms it follows from bounded coefficients after division by $W$ and
   summability of the shifts. The row estimate follows by transposition.
3. For an output index $(n,m)$, cutting the input at total occupation
   $n+m+2$ preserves every coordinate used by the rotated operator at that
   index. The extra two levels cover natural subtraction in the boundary
   formulas. The finite input has a square-summable image under $H$.
   Applying the operator identity there and comparing the required sector
   gives `dual_operator`, namely $KUz=WU(a+b)$ coordinatewise. This avoids
   imposing the stronger condition $Hz\in\ell^2$ on a form-domain vector.
4. Pairing with $Uz$ now gives
   \[
     \sum_i (Uz)_i(KUz)_i
       =\langle UWz,U(a+b)\rangle
       =\langle Wz,a\rangle+\langle Wz,b\rangle .
   \]
   All three pairings are absolutely summable. Summing the first term
   by columns and the second by rows gives the two iterated sums in
   `Bridge.Decomposes`.

## Use and verification

With a compatible rotation `T`, `(Decomposition.physical T).spectral`
takes the one-site hypotheses of `Bridge.Decomposes.spectral`. [Paper.lean](Paper.lean)
uses `Signed.rotation` from [Rotation.lean](Rotation.lean) and `pullback`
from [Conclusion.lean](Conclusion.lean) to supply both inputs.
For a fixed shift $E$, use
`Decomposition.physical (L := fun _ => E) (J := J) (μ := μ) (α := α) T`
when the diagonal is `fun n => Phase.V J μ n + J*α^2 - E`.

Use Lean 4.24.0 and the matching Mathlib release. With `Bridge`, `Regularity`
and their dependencies compiled on the Lean search path, run
`lean Decomposition.lean` in this folder.
