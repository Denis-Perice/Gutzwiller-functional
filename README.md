# On the Gutzwiller mean-field functional for the Bose–Hubbard model I: ground states

**Shahnaz Farhat, Marius Lemm, Denis Périce, and Sören Petrat**

## Abstract

The Bose–Hubbard model is a paradigm for the transition between the Mott insulating and superfluid phases. Its mean-field description (the nonlinear Gutzwiller functional) is empirically highly accurate for numerical calculations of the phase boundaries and was also recently rigorously shown to arise in the large-degree regime. Here, we provide a comprehensive analysis of the Gutzwiller functional. Our main result is the uniqueness of the minimizer modulo the natural symmetries of the functional. To prove this, we sidestep the non-convexity of the Gutzwiller functional by establishing the strict monotonicity of a suitable susceptibility from a Griffiths-type bosonic correlation inequality.

As an application, we provide the first rigorous proof of a phase transition between the Mott insulating and superfluid phases in the Gutzwiller functional. We also study the minimizers in different asymptotic regimes of the phase diagram. For example, we show that in the large-hopping superfluid regime the minimizers converge to coherent states. We supplement our rigorous results with numerical illustrations. We study the analogous problem at positive temperature in a follow-up paper (Part II).

## Repository

- [LEAN](LEAN/) contains the formal proofs of Theorem 1 (ground state uniqueness and phase transition) and Proposition 3 (ground-state limits). See the [Lean instructions](LEAN/README.md) to check the proofs.
- [NUMERICS](NUMERICS/) contains the Python solver for the mean-field ground state and the plotting code used to generate the numerical figures. See the [numerical instructions](NUMERICS/README.md) to run the solver and reproduce the figures.
- [TEX](TEX/) contains the [LaTeX source of the paper](TEX/Gutzwiller-functional.tex).

You can also [explore the phase diagram online](https://denis-perice.github.io/doc_publications/Gutzwiller_functional_phase_diagram_explorer/phase-diagram.html).

## License

This repository is licensed under [CC BY 4.0](LICENSE).
