# Superpolylogarithmic Lower Bound For the Separating Words Problem

Chen Xu and Kenneth Regan · Revision 3 · December 26, 2026

**[Read the paper](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem.pdf)** · [Standalone TeX](current/Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex) · [Lean verification](current/lean/README.md) · [Theorem index](current/lean/README.md#theorem-index) · [Interactive proof reader](current/humanization/README.md)

A deterministic finite automaton separates two words if it accepts exactly one of them. For every sufficiently large $n$, we construct two distinct binary words of length $n$ with the same letter counts such that every separating automaton needs at least

$$
\exp\!\left(c\sqrt{\log n}\right)
$$

states for an absolute constant $c>0$. The proof constructs short identities for permutations and transfers them to arbitrary state transitions.

## Reading and checking the proof

Start with [Theorem 1.1](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem.pdf#page=1) and the [proof tree](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem.pdf#page=3). The [paper guide](current/README.md) links each section to its TeX source. Open [current/humanization/index.html](current/humanization/index.html) in a local browser to explore the proof graph, follow a definition to all its uses, and review the corresponding Lean declarations.

Lean checks [Theorem 1.1](current/lean/SWP/S01Separation/Main.lean#L86) from the [Appendix A inputs](current/Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L9133). The [theorem index](current/lean/README.md#theorem-index) covers 168 internal results and 17 external inputs. See the [scope](current/lean/README.md#scope-of-the-formalization) and [proof policy](current/lean/README.md#proof-policy) for the precise assumptions.

With Git and Elan installed, run these commands from the repository root.

```sh
cd current/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean 4.37.1 and Mathlib. On Windows, run [`.\current\lean\check.cmd`](current/lean/check.cmd) from the repository root to build and audit together. The [local verification guide](current/lean/README.md#local-verification) explains the checks and the 122,546 lines of proof source.

## Versions

Each directory contains one standalone manuscript, its PDF, a guide, a Lean project and a proof reader. The PDF at the root is a copy of the current paper. Repository revisions and [arXiv versions](https://arxiv.org/abs/2612.21244) have separate numbering.

| Revision | Date | Manuscript | Verification | Review |
| --- | --- | --- | --- | --- |
| [3 · `current/`](current/README.md) | December 26, 2026 | [PDF](current/Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf) · [TeX](current/Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex) | [Lean](current/lean/README.md) | [Reader](current/humanization/README.md) |
| [2 · `rev2/`](rev2/README.md) | December 17, 2026 | [PDF](rev2/A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.pdf) · [TeX](rev2/A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.tex) | [Lean](rev2/lean/README.md) | [Reader](rev2/humanization/README.md) |
| [1 · `rev1/`](rev1/README.md) | December 13, 2026 | [PDF](rev1/Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v1.pdf) · [TeX](rev1/Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v1.tex) | [Lean](rev1/lean/README.md) | [Reader](rev1/humanization/README.md) |

For offline review, open the [version selector](current/humanization/versions.html) from a local checkout. The Revision 2 reader covers the earlier cube-root argument. Its [guide](rev2/README.md) explains the logarithmic improvement in the December 17 manuscript.
