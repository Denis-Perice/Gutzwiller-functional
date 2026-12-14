# Coherent trial energy

The theorem `Gutzwiller.Coherent.trial` proves `eq:coherent-energy` in `TEX/Content/2_Proofs.tex` for the complex occupation space `Gutzwiller.State`. For every real $J$ and $\mu\ge0$ it supplies a normalized state of finite second moment and energy $-\mu^2/2$.

`Z_eq_exp` identifies the normalization $\sum_{k=0}^\infty \mu^k/k!=e^\mu$. Thus $p_n=e^{-\mu}\mu^n/n!$ and `state_apply` gives the coefficients $e^{-\mu/2}(\sqrt{\mu})^n/\sqrt{n!}$ of the coherent state in Proposition 2(a). The recursion $(n+1)p_{n+1}=\mu p_n$ requires no division by $\mu$, so the vacuum is included.

- `prob_sum`, `first` and `second` give the convergent series for unit mass and number moments $\mu$ and $\mu^2+\mu$.
- `state` takes amplitudes $\sqrt{p_n}$. The coordinate identity `annihilation` yields `field_sum` and `radius` with value $\sqrt\mu$.
- `diagonal_sum` gives $J\mu-\mu^2/2$. Subtracting $J\mu$ proves `energy` and hence `trial`.

This is the variational upper bound used in the occupation estimate. [CoherentLimit.lean](CoherentLimit.lean) uses the same trial state to prove convergence of minimizers as J tends to infinity.

Run `lean Coherent.lean` with Lean 4.24.0, Mathlib and the compiled project imports on `LEAN_PATH`.
