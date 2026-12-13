# Quasipolynomial positive identities and deterministic word separation

**Chen Xu and Kenneth Regan · Working draft · December 13, 2026**

[Read the paper](pdf/quasipolynomial_identities.pdf) · [Group-theoretic inputs](pdf/group_inputs.pdf) · [Lean proof](lean/README.md) · [Verification report](lean/verification.txt)

A deterministic finite automaton separates two words when it accepts
exactly one of them. For every sufficiently large $n$, there are two
distinct binary words of length $n$ with equal counts of each letter
such that every complete DFA separating them has at least

$$
\exp\left(c\left(\frac{\log n}{\log\log n}\right)^{1/4}\right)
$$

states, for an absolute constant $c>0$. The letters can act by
arbitrary functions on the states. For every fixed real $a$, the
required state count divided by $(\log n)^a$ tends to infinity.
Section 15 fixes one sequence of pairs by a finite search that works
for all these exponents. The search is expensive.

## How the proof works

An identity is a pair of distinct words that act identically for all
assignments of their letters. Let $h_T(k)$ and $h_S(k)$ be the least
common lengths of equal-length binary identities for all transformations
and for permutations on $k$ points, respectively.

* **Section 2** constructs a common word $W$ for which $xW$ and $yW$
  permute the image of $W$ on every table with at most $k$ points.
  This gives $h_T(k)\le \exp(O((\log k)^2))h_S(k)$.
* **Sections 3–14** construct a single positive identity for all
  permutation assignments, with
  $h_S(k)\le \exp(O((\log k)^4\log\log k))$.
  The main difficulty is placing letters at common positions when
  the periods of the simple quotients vary with the assignment.
* **Sections 1 and 15** pass from the length estimate to every
  sufficiently large word length. Swapping two equal-length blocks
  makes the letter counts agree.

## What Lean verifies

The transfer, the exact relationship between separation and identity
length, and the finite witness search are proved without group theory
hypotheses. The asymptotic lower bound has explicit external inputs.

The main formal proof starts from
[`DFA.Verification.StandardData`](lean/DFA/Catalogue.lean).
This hypothesis specifies which families cover the nonabelian finite
simple groups, their group and outer automorphism orders, and certain
standard subgroups. The [companion note](pdf/group_inputs.pdf) gives
the mathematical justification in Section 6. These facts, including
the classification of finite simple groups, remain outside Lean.

From these inputs Lean derives the subgroup index estimate by counting
fixed points, proves the primitive action reduction and the alternating
group diameter bound, and checks the remaining argument through
Mathlib's `DFA.accepts`. Start with
[`DFA.separation_from_structure` and `DFA.superpolylog_from_structure`](lean/DFA/Structure.lean).
A separate [proof from three references](lean/DFA/MainResults.lean)
uses the results of Maróti, Kohl, and Helfgott and Seress directly.

For a check of all three group statements in the forms used by the
paper, see [`DFA.references_from_indices`](lean/DFA/MarotiDerivation.lean).
That proof uses the [order and subgroup index data](lean/DFA/IndexRows.lean)
described in Sections 3 and 5 of the companion note. It includes
the full action on tuples of subsets in the primitive case.
Appendices A and B give the sources for the finite cases and the
calculations behind the index bounds for groups of Lie type.

## Reproduce the checks

With Elan, Git and Python 3.9 or newer installed, run from the
repository root

```sh
cd lean
lake build DFA
lake env lean Audit.lean
lake env python3 rebuild.py
```

The last command recompiles the project and replays every project
theorem and its dependencies in a fresh Lean kernel environment.
See the [Lean guide](lean/README.md) for pinned versions, building
without the Mathlib cache, the scope of the replay and the
correspondence with the paper. Running
`python3 verify.py` in `lean/` just checks that the saved report
matches the sources.

To typeset the [paper](quasipolynomial_identities.tex) and the
[companion note](group_inputs.tex) from the repository root, use a
TeX distribution with pdfLaTeX, latexmk, Latin Modern, microtype and TikZ.

```sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build quasipolynomial_identities.tex group_inputs.tex
```

In Overleaf, select `quasipolynomial_identities.tex` as the main
document for the paper or `group_inputs.tex` for the companion note.
Both compile with pdfLaTeX and have their own bibliographies.

The paper and proof were developed with AI assistance, as described
in the manuscript. This draft is intended for independent review.
