# Superpolylogarithmic Lower Bound For the Separating Words Problem

Chen Xu and Kenneth Regan · Revision 3 · December 26, 2026 · [All versions](../README.md#versions)

**[Read the paper (PDF)](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf)** · [LaTeX source](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex) · [Lean proof](lean/README.md) · [Theorem index](lean/README.md#theorem-index)

How many states does a deterministic finite automaton need to distinguish two binary words? For every sufficiently large $n$, we construct two distinct words of length $n$ with the same letter counts such that every automaton separating them needs at least $\exp(c\sqrt{\log n})$ states for an absolute constant $c>0$.

## Reading the paper

For an interactive review, open [humanization/index.html](humanization/index.html) in a browser from a local checkout. The [review guide](humanization/README.md) explains how to follow the graph, open definitions and Lean declarations, and export comments. The [editable review copy](humanization/review.tex) is separate from the main manuscript.

Start with [Theorem 1.1](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf#page=1), the [proof tree](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf#page=3), or the [table of contents](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf#page=4). In the proof tree, the result number opens the statement and the page number opens the proof.

| Section | TeX source | Lean source |
| --- | --- | --- |
| 1 | [Introduction](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L174) | [S01Separation](lean/SWP/S01Separation/) |
| 2 | [Separating words and constructing identities](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L381) | [S02Identities](lean/SWP/S02Identities/) |
| 3 | [Constructing words in finite groups](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L1145) | [S03GroupWords](lean/SWP/S03GroupWords/) |
| 4 | [Period trees and abelian comparisons](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L2482) | [S04Periods](lean/SWP/S04Periods/) |
| 5 | [Recognizing simple groups and generating kernels](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L2835) | [S05SimpleGroups](lean/SWP/S05SimpleGroups/) |
| 6 | [From permutation identities to actions on factors](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L3604) | [S06FactorActions](lean/SWP/S06FactorActions/) |
| 7 | [Reading and routing the factor orbits](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L5309) | [S07OrbitRouting](lean/SWP/S07OrbitRouting/) |
| 8 | [Combining the orbit comparisons](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L6797) | [S08OrbitComparisons](lean/SWP/S08OrbitComparisons/) |
| A | [External results for the main theorem](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L9133) | [AppendixA](lean/SWP/AppendixA/) |

## Formal verification

Lean checks the deduction of [Theorem 1.1](lean/SWP/S01Separation/Main.lean#L86) from the [Appendix A inputs](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex#L9133). The [permutation reduction](lean/SWP/S01Separation/Main.lean#L57) and the [root construction in Lemma 8.24](lean/SWP/S01Separation/Main.lean#L38) hold before the diameter estimate is applied.

[Corollary 2.6](lean/SWP/S01Separation/Main.lean#L69) separates the cost of the construction from the diameter of the alternating groups. [Theorem 1 of Bucić, He and Kučerák](https://hexagonmath.org/pdf/2612.04299v2#page=1) bounds that diameter by a polynomial. Lean takes this result as the explicit hypothesis [A.17](lean/SWP/AppendixA/AlternatingDiameter.lean#L12) and proves the resulting identity lengths and separation bound.

The paper and the [Lean proof guide](lean/README.md#proof-guide) explain how a single choice of words works across all assignments. Lemmas 2.7–2.9 choose a finite list of moves before the transition table. Corollaries 4.5–4.6 choose positions before the abelian image. Lemmas 8.17 and 8.24 combine the choices across all factor orbits within a uniform length bound.

The [theorem index](lean/README.md#theorem-index) links 168 internal results and 17 external inputs to the manuscript and Lean declarations. See the [scope](lean/README.md#scope-of-the-formalization), [proof policy](lean/README.md#proof-policy), and [local verification commands](lean/README.md#local-verification).

## Building the PDF

The [TeX manuscript](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex) includes its bibliography. Set it as the main document in Overleaf or use pdfLaTeX and latexmk locally. From the repository root, run

```sh
cd current
latexmk -pdf -halt-on-error -file-line-error -interaction=nonstopmode "Superpolylogarithmic Lower Bound For the Separating Words Problem_v3.tex"
latexmk -c "Superpolylogarithmic Lower Bound For the Separating Words Problem_v3.tex"
```

The first command after `cd` writes [the versioned PDF](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf). The last command removes the temporary TeX files. When releasing a new build, copy the PDF to the [repository root](../README.md) under the paper title without the version suffix. The [reader](humanization/README.md#editing-the-review-copy) and its review manuscript are maintained separately.
