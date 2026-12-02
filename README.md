# Oscillating convolution ratios on a torsion-free group

Peiwei Wu and Qian Peng · [Read the paper](paper.pdf) · [Version DOI](https://doi.org/10.5281/zenodo.24746416)

MSMalekan asked whether every normalized absolute coefficient of a positive convolution square has a limit on a torsion-free group. We construct two explicitly defined lamp groups and a central element in their product with an infinite cyclic group. At this element the absolute coefficient ratio of the powers visits every neighborhood of every point of [0, 1] arbitrarily late. The phenomenon occurs on a finitely generated solvable group. The paper gives a criterion in terms of two crossing return probabilities, then verifies it using boxes and short independent commutators.

## Reading and checking the proof

[English TeX source](paper.tex) · [Lean source](verification/Counterexample.lean)

The proof is self-contained modulo Mathlib. With [Elan](https://lean-lang.org/install/), Git and Internet access, run the following from the repository root.

```sh
cd verification
lake exe cache get
lake env lean Counterexample.lean
```

The toolchain is Lean 4.33.1. The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its transitive dependencies. The last lines give the axiom reports. To compile the manuscript independently, run `tectonic paper.tex` in the repository root, or use a standard LaTeX installation.

| Mathematical step | Lean declaration |
| --- | --- |
| The class-two lamp group and shift; torsion-freeness | `MO303786.LampGroup`, `MO303786.lampGroup_orderOf_eq_zero` |
| Short independent commutators force escape | `MO303786.exists_walk_escape`, `MO303786.lamp_return_upper` |
| Tents on boxes give lower estimates at the chosen scales | `MO303786.lamp_heat_lower_exp` |
| Fourier coefficients and the two crossing tests | `MO303786.beta_one_moment`, `MO303786.disproof_of_crossing_return` |
| Smoothness along even powers | `MO303786.even_ratio_smooth` |
| Negative answer to the stated question | `OMA.disproof` |
| Interval of accumulation values for the normalized absolute coefficients | `MO303786.convolution_ratio_full_interval` |

## Provenance

The mathematical question is [MathOverflow 303786](https://mathoverflow.net/q/303786), posed by MSMalekan on June 27, 2018. The Left to Solve statement credits the account `petepp2` for the translation into Lean. The authors' original disproof was submitted as [pull request 181261](https://github.com/lefttosolve2/open-math-agents/pull/181261), source commit `4ccf1904d7e734bd261b24663518b92fffe63973`. This independent distribution makes the original universal statement available as a proposition, includes its adjoint convention, and proves the negation without importing an unproved statement. The new interval theorem uses the same explicit witnesses.

## Author contributions and use of AI

Peiwei Wu and Qian Peng prepared this paper from their solution to MSMalekan's question. They used Codex to develop the construction and proof, formalize and test the argument in Lean, check the literature, and draft and revise the exposition.
