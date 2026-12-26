# Superpolylogarithmic Lower Bound For the Separating Words Problem

Chen Xu and Kenneth Regan · Revision 1 · December 13, 2026 · [All revisions](../README.md#versions)

[Read the paper](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v1.pdf) · [TeX source](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v1.tex) · [Lean proof](lean/README.md) · [Axioms](lean/AXIOMS.md) · [Review copy](humanization/README.md)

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

Start with [Paper.lean](lean/DFA/Paper.lean).
`DFA.separation_bound` gives the bound for every sufficiently large
length using Mathlib's `DFA.accepts`. `DFA.superpolylog` proves the
limit for every real exponent. `DFA.identity_lengths` bounds both
shortest lengths and `DFA.balanced_identities` gives witnesses.
None of these statements takes group-theoretic arguments.

**Axioms of the main proof.** Lean reports four axioms for the DFA
bound. Three are standard Lean foundations (`propext`, `Classical.choice`,
`Quot.sound`). The fourth,
[`DFA.Cited.finiteSimpleGroups`](lean/DFA/Cited.lean), collects the
classification of nonabelian finite simple groups, standard
realizations and outer automorphism orders. It includes group orders
for a finite list and for the exceptional families other than Suzuki.
The [precise statement](lean/DFA/Families.lean) gives the data for
each family. This is a collection of facts from several sources,
including [Wilson’s book](https://doi.org/10.1007/978-1-84800-988-2),
the [ATLAS](https://brauer.maths.qmul.ac.uk/Atlas/v3/) and
[Steinberg’s automorphism theorem](https://doi.org/10.4153/CJM-1960-054-6).
We checked how the cited results supply each input. Our
[group verification note](lean/verification/group_inputs.pdf) records
these checks. The cited facts remain external to Lean.

**What follows in Lean.** For the classical and Suzuki families,
Lean bounds the group orders directly by counting matrices. It
constructs the linear and affine subgroups used to count fixed
points on cosets. It derives [Kohl’s outer automorphism inequality](https://stefan-kohl.github.io/preprints/outbound.pdf),
a primitive action reduction and the alternating-group diameter
estimate of [Helfgott and Seress](https://doi.org/10.4007/annals.2014.179.2.4).
It then proves the identity and DFA bounds. The transfer, the exact
relationship between separation and identity length, and the finite
witness search use only Lean's usual foundations.

**Independent comparison.** [ReferenceResults.lean](lean/DFA/ReferenceResults.lean)
derives the form of [Maróti’s Theorem 1.1](https://users.renyi.hu/~maroti/primitive.pdf)
used here, including the action on tuples of subsets. It also derives
the outer automorphism and diameter bounds above.
Its own [`DFA.Cited.subgroupIndices` axiom](lean/DFA/IndexCited.lean) combines the
classification and full order formulas with [subgroup index bounds](lean/DFA/IndexFormulas.lean)
from Appendices A and B of the verification note. This gives a second proof of the
permutation estimate. The main proof uses no subgroup index tables.

The [axiom list](lean/AXIOMS.md) explains each assumption.
The [verification report](lean/verification.txt#L2034-L2058) lists
the dependencies of each public theorem. The kernel replay checks
that each result uses exactly its intended external axiom.

## Reproduce the checks

The [paper proof](lean/README.md) and the [December 16 review proof](humanization/lean/README.md) are separate Lean 4.19.0 projects. The review proves additional results about pairs of runs and short words. Each project includes a kernel replay and a saved transcript.

With Python 3.9 or later, run the shared [report checker](lean/verify.py) from the repository root to compare each project with its transcript. On Windows, use `python` if that is the name of your interpreter.

```sh
python3 rev1/lean/verify.py
python3 rev1/lean/verify.py --review
```

Each archived digest includes its local `rebuild.py`. Both projects retain that file so they can reproduce their reports independently. For a new verification with Elan, Git and Python on Linux or WSL, run

```sh
cd rev1/lean
lake exe cache get
lake build DFA
lake env lean Audit.lean
lake env python3 rebuild.py
```

The last command recompiles the project and replays every project theorem and its dependencies in a fresh Lean kernel environment. The [Lean guide](lean/README.md#reproduce-the-verification) describes the scope of the replay.

## Building the PDF

The [source](Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v1.tex) is self-contained. From this directory run

```sh
latexmk -pdf -halt-on-error "Superpolylogarithmic Lower Bound For the Separating Words Problem_v1.tex"
latexmk -c "Superpolylogarithmic Lower Bound For the Separating Words Problem_v1.tex"
```

The paper and proof were developed with AI assistance, as described in the manuscript.
