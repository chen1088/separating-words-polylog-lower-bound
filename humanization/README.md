# Review copies of the separating words paper

The [current revision 2](../revision/README.md) and its [Lean proof](../revision/lean/README.md) include the additional logarithmic factor. The version 2 reader preserves the annotations and [declaration index](../revision/lean/README.md#guide-to-the-proof) for the earlier cube-root proof.

Open the [version selector](index.html) in a browser from a local checkout. Each folder contains a complete article, a proof reader that works offline, its source generator and tests, and a record of human input.

| Review | Working copy | Human input | Formal proof |
| --- | --- | --- | --- |
| [Version 1](ver1/README.md) · Fourth root of log *n* | [PDF](ver1/quasipolynomial_identities.pdf) · [TeX](ver1/quasipolynomial_identities.tex) · [Reader](ver1/index.html) | [Log 1](ver1/HUMAN_INPUT.md) | [Version 1 Lean project](ver1/lean/README.md) |
| [Version 2](ver2/README.md) · Cube root of log *n* | [PDF](ver2/superpolylogarithmic_lower_bound.pdf) · [TeX](ver2/superpolylogarithmic_lower_bound.tex) · [Reader](ver2/index.html) | [Log 2](ver2/HUMAN_INPUT.md) | [Revision Lean project](../revision/lean/README.md) |

The [original paper](../quasipolynomial_identities.tex) and its [formalization](../lean/) remain at the root. The [new paper and proof](../revision/README.md) are in `revision/`. Each review has its own TeX, PDF, figures, dependency graph, comments and verification marks. Editing a review does not edit either paper. Version 2 links to the Lean project next to the revised paper so its formal references have a single source.

The readers keep notes in browser storage. Export comments before moving files or clearing storage. The old reader’s URL fragments still identify version 1 entries. A checkmark means that the reader marked an entry. See the Lean reports for the automated checks and the input records for any human review.

From the repository root, run `python3 humanization/test_versions.py` with Python Playwright and Chromium to check the version switch, old entry links, separate comments and marks, and the three-color diagram. The test uses a temporary browser profile and a local server. Each version also has tests for its own proofs and diagrams.
