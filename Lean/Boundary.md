# Joint convergence at the Mott boundary

The namespace `Gutzwiller.Boundary` treats the positive-hopping case of Proposition 2(b) and the limit of the order parameter in Theorem 1(e). Both $J_i$ and $\mu_i$ may vary. The statements apply to sequences and to paths along any countably generated filter, including one-sided real limits.

## Results

Assume $(J_i,\mu_i)\to(J,\mu)$ with $J>0$ and let $u_i$ eventually minimize the full nonlinear energy at $(J_i,\mu_i)$. The states are normalized complex sequences with finite second occupation moment.

- `extract_minimizer` gives a subsequential limit minimizing at $(J,\mu)$, with convergence of the coordinates, field modulus, density and second moment. This step uses no phase classification.
- `radius_tendsto_zero` gives $\alpha_i\to0$ at $J=J_c(\mu)$. It supplies the vanishing order parameter used in the critical expansion.
- `mott_limits` applies when $\mu>0$ and $0<J\le J_c(\mu)$. With $k=\lceil\mu\rceil$, it gives
  $$
  \alpha_i\to0,\qquad \rho_i\to k,\qquad \alpha_i^2/\rho_i\to0.
  $$
  The nonnegative amplitudes converge in $\ell^2$ to the number state $|k\rangle$. There are global phases $|z_i|=1$ such that both $z_i u_i-|k\rangle$ and $N(z_i u_i-|k\rangle)$ converge to zero in $\ell^2$.

The last two results use `Conclusions J μ` only at the limiting parameters, through its `superfluid` and `atomic` fields. [Paper.lean](Paper.lean) proves `conclusions` for every J > 0. [Results.lean](Results.lean) applies it in `Gutzwiller.mott_limit`. The approach may be from either side. The positive-hopping condition excludes the degenerate atomic rays treated in `AtomicRay.lean`. The cubic response expansion and critical exponent are separate from this argument.

## Proof

Vacuum comparison gives $q_i=\langle N^2\rangle_i\le4(\mu_i+1/2)^2$. After extraction, the remainder $R_i(u_i)$ in $E_i(u_i)=q_i/2+R_i(u_i)$ converges by compactness of the density and field. For any fixed trial state $w$,
$$
q_i\le q(w)+2\bigl(R_i(w)-R_i(u_i)\bigr).
$$
Lower semicontinuity identifies the limit $u$ as a minimizer. Taking $w=u$ makes this upper bound sharp, so the second moments converge as well.

At the Mott endpoint every such limit is a phase multiple of $|k\rangle$. Align the $k$-th coordinate by a single phase. The squared distance to $|k\rangle$ is then $2-2|u_i(k)|$, and the squared distance after applying $N$ is $q_i+k^2(1-2|u_i(k)|)$. Both tend to zero.

## Verification

Run `lean Boundary.lean` with Lean and Mathlib 4.24.0 and the compiled project modules `MainTheorem`, `AtomicRay` and their dependencies on `LEAN_PATH`.
