# Occupation tail in Theorem 1(c)

The main theorem is `Gutzwiller.Tail.occupation_decay`. It bounds the
actual series of squared amplitudes by the explicit ceiling raised to
the power $3n$, divided by $(n!)^3$, for every $n$ including zero.

## Inputs

- The real amplitudes are nonnegative and normalized. The series defining
  the first two number moments and the order parameter converge.
- The energy does not exceed the trial energy $-\mu^2/2$.
- The shifted ground-state equation holds in the occupation basis at
  each positive occupation. Both $J$ and $\mu$ are nonnegative.

[MinimizerTail.lean](../Minimization/MinimizerTail.lean) derives the moment and coordinate
hypotheses for complex superfluid minimizers. [Coherent.lean](Coherent.lean)
provides the trial energy. [GroundState.lean](../GroundState.lean) includes the resulting
bound in `conclusions`. The proof derives the projected energy inequality.

## Proof

The two moment inequalities follow by summing squares. The trial comparison
then gives the cutoff in the paper. For the projection estimate, the proof
sums the coordinate equation over a finite interval above the cutoff. The
boundary term used at the edge from $i$ to $i+1$ is

$$
J\alpha\bigl(\sqrt{i+1}\,\psi_i\psi_{i+1}-(i+1)\psi_{i+1}^2\bigr).
$$

Young's inequality at the next edge gives a telescoping lower bound.
The first moment controls the outer endpoint as the interval grows.
Squaring the resulting estimate and handling a zero tail separately gives
the cubic recurrence. The last step is induction on the factorial weight.
