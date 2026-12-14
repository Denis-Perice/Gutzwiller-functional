# Tensor correspondence and strict susceptibility decay

Lean 4.24.0 with mathlib v4.24.0. With mathlib available, run
`lake env lean Tensor.lean` from this folder. To check the combined result,
compile `Tensor.lean` and `Correlation.lean` first, then run `lean Bridge.lean`
with their compiled modules and mathlib on the Lean search path.

## What is proved

`Tensor.lean` uses actual real Hilbert spaces $\ell^2(\mathbb N)$ and
$\ell^2(\mathbb N^2)$. The one-site diagonal includes subtraction of the ground
energy, and $r=J\alpha$. Write $L$ for the resulting Jacobi operator. Starting
from
\[
  \|\varphi\|=1,\quad L\varphi=0,\quad LX=a\varphi-m\varphi,\qquad
  m=\langle\varphi,a\varphi\rangle,
\]
the file constructs
\[
  D_\varphi X=(X\otimes\varphi-\varphi\otimes X)/\sqrt2.
\]
It proves the product inner-product rule by summing on the countable
product and checks the doubled equation coordinate by coordinate. In
particular the term $m\varphi$ cancels and the result is orthogonal to
$\varphi\otimes\varphi$. Adding any multiple of $\varphi$ to $X$ leaves this
construction unchanged.

`Rotation.correspondence` produces the normalized doubled ground vector
$\Psi$ and a solution $x$ of $Kx=c\Psi$ in the number form domain. It proves
the convergent series identity
\[
 \langle c^*\Psi,x\rangle
  =-\langle a^*\varphi,X\rangle +m\langle\varphi,X\rangle.
\]
For $X=R\,a\varphi$ the last term vanishes by orthogonality, as in
`Rotation.resolvent_pairing`. The more general identity allows the use of
the explicit response vector in `Correlation.lean`.

`Bridge.doubles` supplies the transport predicate of the correlation proof.
`Correlation.Doubles.negative` gives the strict sign of the centered pairing.
`Correlation.hilbert_susceptibility` then gives the negative derivative.

## Inputs and their proofs

`Tensor.Rotation` specifies a real linear
isometry preserving the vacuum coordinate, intertwining the number and
Hamiltonian matrices and the two relative ladder actions on symmetric
vectors. In real coordinates one can first pass to the sum and difference
modes, then multiply the coefficients in relative occupation $k$ by
$(-1)^{k(k+1)/2}$. The sign on creation records the opposite phases in
$c$ and $c^*$. [Beam.lean](Beam.lean) and [Rotation.lean](Rotation.lean) construct this
basis change in `Signed.rotation`.

`Bridge.Spectral` requires form nonnegativity and simplicity of the doubled
nullspace. `Bridge.Decomposes.spectral` reduces this input to one-site form
nonnegativity and simplicity, given the form-domain change of basis and
the convergent row and column decomposition of the form. It proves that
each null vector is proportional to the rotated product vector.

`Decomposition.physical` proves the form identity. `pullback` in
[Conclusion.lean](Conclusion.lean) proves the one-site spectral hypotheses.
[Paper.lean](Paper.lean) combines them with the branch estimates in
`Regularity` and `Differentiability` to prove `strict_decay` for J > 0.
This argument uses the doubled resolvent equation directly and needs no
heat-kernel representation.
