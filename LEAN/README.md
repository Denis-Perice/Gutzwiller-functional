# Gutzwiller ground states in Lean

The statements follow the order of the [paper](../TEX/Content/1_Intro.tex).

| File | Declarations |
| --- | --- |
| [Theorem1.lean](Theorem1.lean) | `Gutzwiller.Theorem1.part_a` through `part_e`, with `part_e_transverse` for paths crossing a Mott lobe |
| [Proposition3.lean](Proposition3.lean) | `Gutzwiller.Proposition3.part_a` through `part_d`, with `part_b_ray` for the limit at zero hopping |

[Occupation.lean](Theorem1ABCD/LinearProblem/Occupation.lean) defines the normalized complex states and the energy. In [GroundState.lean](Theorem1ABCD/GroundState.lean), `canonical` proves existence and uniqueness among nonnegative minimizers for every J > 0. Both statements use the resulting `φ₀ J μ`, its order parameter `α₀ J μ` and its density `ρ₀ J μ`. Theorem 1(b) identifies the complex field with this real order parameter.

## Proofs

- [Theorem 1(a)–(d)](Theorem1ABCD/) starts with the [linear problem](Theorem1ABCD/LinearProblem/) and the [zero-source limits](Theorem1ABCD/ZeroSource/). The [scalar reduction](Theorem1ABCD/Minimization/) isolates strict susceptibility decay as an input. The [doubled-space argument](Theorem1ABCD/Correlation/) supplies it by a direct resolvent estimate. At an atomic tie, [Convexity.m](Theorem1ABCD/Convexity.lean) uses the right limit at zero.
- [Proposition 3](Proposition3/) proves the coherent, Mott, atomic-ray and density limits. [StrongLimits.lean](Proposition3/StrongLimits.lean) converts occupation estimates into norm convergence in complex ℓ². Part (d) gives weak convergence.
- [Theorem 1(e)](Theorem1E/) uses the vanishing order parameter from [Boundary.lean](Proposition3/Boundary.lean) and the cubic response. [SmoothEnergy.lean](Theorem1E/SmoothEnergy.lean) identifies the ordinary fourth derivative and the prefactors. No proof of Proposition 3 imports Theorem 1(e).

## Check the proofs

Install Git and Elan, then open the folder containing `lakefile.toml` in VS Code. Keep all three proof directories alongside the two statement files and `Audit.lean`. The project pins Lean and Mathlib to version 4.24.0.

Run each command from this folder. Wait for a successful build before running the audit.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled Mathlib files. After source edits, repeat the last two commands.

[Audit.lean](Audit.lean) prints the axioms of the main results. It recursively checks that the two statement files import every proof module, then checks every declaration in those modules, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A stale source from the former flat layout will cause a missing-import error.
