# Compactness in occupation coordinates

Run `lean Compactness.lean` with Lean and Mathlib 4.24.0 on the import path.

The theorem `Gutzwiller.Compactness.compactness` proves the four convergences in `eq:ground-moment-observables`, the application with $k=1$ of `lem:compactness` in Section 3 of the Gutzwiller paper. The states are complex sequences indexed by all natural numbers. The hypotheses are normalization and a common bound $C$ on the second occupation moment.

Along one strictly increasing subsequence, the limit $u$ is normalized and has second moment at most $C$. The theorem gives coordinatewise convergence, convergence of both
$$
\sum_n |u_{j,n}-u_n|^2,\qquad
\sum_n n|u_{j,n}-u_n|^2
$$
to zero, and convergence of the mean occupation and the complex field
$\sum_n\sqrt{n+1}\,\overline{u_n}u_{n+1}$. The second displayed sum is the squared distance after applying the annihilation operator. Every strict lower bound on the limiting second moment holds eventually on the subsequence. Convergence of second moments is not assumed or asserted.

The proof extracts a subsequence in the countable product of closed complex unit disks. `Control.tail` bounds the omitted series beyond a finite cutoff. The bounds for the mass, first moment, squared differences and adjacent-coordinate products imply convergence of the corresponding infinite sums. `State.distances` proves summability for the two distance series independently of their limits.

The general lemma for arbitrary $k>0$ and all compact operators is outside this file. No spectral, positivity or decay assumptions enter this coordinate argument.
