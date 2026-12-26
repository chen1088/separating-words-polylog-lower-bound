# Version 2 · A stronger superpolylogarithmic lower bound

The [December 17 revision](../README.md) and its [Lean proof](../lean/README.md) include the additional logarithmic factor. The version 2 reader preserves the annotations and [declaration index](../lean/README.md#guide-to-the-proof) for the earlier cube-root proof.

[Open the reader](https://chen1088.github.io/separating-words/review/ver2/) · [Review PDF](superpolylogarithmic_lower_bound.pdf) · [Review TeX](superpolylogarithmic_lower_bound.tex) · [Commit history](https://github.com/chen1088/separating-words-polylog-lower-bound/commits/main/) · [Lean guide](../lean/README.md) · [All versions](../../current/humanization/versions.html)

The review copy adds a worked five-position example to Lemma 13.3 and a discussion of why the kernel orbit corrections must preserve all the good orbits. It has its own TeX, figures, proof graph and review history. The [revised article](../README.md) and [Lean source](../lean/) are together under `rev2/`.

## Where to start

1. [Theorem 1.1](index.html#th:separation) gives the bound on states. [Theorem 1.2](index.html#th:bounds) gives the length estimate and the cost of the pair-table transfer.
2. For the diameter argument start at [Proposition E.1](index.html#ap:prop:descent). Follow its prerequisite [Corollary C.3](index.html#ap:cor:lift) to see why the quotient estimate needs a transitive kernel. Continue through [Lemma F.1](index.html#ap:lem:grow) to [Theorem A.1](index.html#ap:th:diam).
3. For the positive words, [Lemma 8.3](index.html#lem:pair-gate) explains the two conjugacy classes. [Lemma 13.3](index.html#lem:three-colors) shows why three colors suffice, including when a cycle has odd length.
4. [Theorem 15.2](index.html#th:short-ranks) and [Proposition 15.3](index.html#prop:rank-limit) explain what a large rank means and why the range stops below a full logarithm.

## Using the reader

Open `index.html` from a local checkout or use the hosted link. The proof, graph, diagrams and definitions work offline. Search by number, title or label. **Neighborhood** limits the graph to direct connections. On a phone use **Dependency graph** to open that panel. Select the version name to return to the version selector.

All 89 numbered theorems, propositions, corollaries and lemmas have source links under **Lean declarations**. See [the guide](../lean/README.md#guide-to-the-proof) for differences in formulation and [the input record](../lean/AXIOMS.md) for external hypotheses. Links to GitHub need a connection.

The three readers have separate browser storage. A checkmark in version 1 has no effect here. Changes to the version 2 TeX require fresh checks. Stars, flags and comments stay attached to labels. **Export manuscript comments** creates a Markdown file with targets, source lines and the TeX digest. Export before clearing storage or moving the checkout. No comments are uploaded automatically.

## Archived reader

The checked-in [reader](index.html) works without a build. The [original generators and tests](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/65603cb3cfb2eb2f5c13a52fd4ae4043f26bd448/humanization/ver2) are preserved in Git history. The [current browser test](../../current/humanization/test_reader.py) also checks navigation and separate marks and comments across the three readers.
