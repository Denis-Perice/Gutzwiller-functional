# Gutzwiller ground states in Lean

Start with [Paper.lean](Paper.lean) for Theorem 1(a)–(d), [SmoothEnergy.lean](SmoothEnergy.lean) for the critical exponent in 1(e), and [Results.lean](Results.lean) for the ground-state limits in Proposition 3 (formerly Proposition 2).

## Check the proofs

With Git and Elan installed, run these commands from `LEAN/`. The project pins Lean and Mathlib to version 4.24.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command runs [Audit.lean](Audit.lean), which checks that all proof modules use only `propext`, `Classical.choice` and `Quot.sound` as axioms.
