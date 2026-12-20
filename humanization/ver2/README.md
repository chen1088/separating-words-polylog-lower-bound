# Version 2 · A stronger superpolylogarithmic lower bound

The [current revision 2](../../revision/README.md) and its [Lean proof](../../revision/lean/README.md) include the additional logarithmic factor. The version 2 reader preserves the annotations and [declaration index](../../revision/lean/README.md#guide-to-the-proof) for the earlier cube-root proof.

[Open the reader](https://chen1088.github.io/separating-words/review/ver2/) · [Review PDF](superpolylogarithmic_lower_bound.pdf) · [Review TeX](superpolylogarithmic_lower_bound.tex) · [Commit history](https://github.com/chen1088/separating-words-polylog-lower-bound/commits/main/) · [Lean guide](../../revision/lean/README.md) · [Both versions](../README.md)

The review copy adds a worked five-position example to Lemma 13.3 and a discussion of why the kernel orbit corrections must preserve all the good orbits. It has its own TeX, figures, proof graph and review history. The [revised article](../../revision/README.md) and [Lean source](../../revision/lean/) are together under `revision/`.

## Where to start

1. [Theorem 1.1](https://chen1088.github.io/separating-words/review/ver2/#th:separation) gives the bound on states. [Theorem 1.2](https://chen1088.github.io/separating-words/review/ver2/#th:bounds) gives the length estimate and the cost of the pair-table transfer.
2. For the diameter argument start at [Proposition E.1](https://chen1088.github.io/separating-words/review/ver2/#ap:prop:descent). Follow its prerequisite [Corollary C.3](https://chen1088.github.io/separating-words/review/ver2/#ap:cor:lift) to see why the quotient estimate needs a transitive kernel. Continue through [Lemma F.1](https://chen1088.github.io/separating-words/review/ver2/#ap:lem:grow) to [Theorem A.1](https://chen1088.github.io/separating-words/review/ver2/#ap:th:diam).
3. For the positive words, [Lemma 8.3](https://chen1088.github.io/separating-words/review/ver2/#lem:pair-gate) explains the two conjugacy classes. [Lemma 13.3](https://chen1088.github.io/separating-words/review/ver2/#lem:three-colors) shows why three colors suffice, including when a cycle has odd length.
4. [Theorem 15.2](https://chen1088.github.io/separating-words/review/ver2/#th:short-ranks) and [Proposition 15.3](https://chen1088.github.io/separating-words/review/ver2/#prop:rank-limit) explain what a large rank means and why the range stops below a full logarithm.

## Using the reader

Open `index.html` from a local checkout or use the hosted link. The proof, graph, diagrams and definitions work offline. Search by number, title or label. **Neighborhood** limits the graph to direct connections. On a phone use **Dependency graph** to open that panel. Select the version name to switch readers.

All 89 numbered theorems, propositions, corollaries and lemmas have source links under **Lean declarations**. See [the guide](../../revision/lean/README.md#guide-to-the-proof) for differences in formulation and [the input record](../../revision/lean/AXIOMS.md) for external hypotheses. Links to GitHub need a connection.

The two readers have separate browser storage. A checkmark in version 1 has no effect here. Changes to the version 2 TeX require fresh checks. Stars, flags and comments stay attached to labels. **Export manuscript comments** creates a Markdown file with targets, source lines and the TeX digest. Export before clearing storage or moving the checkout. No comments are uploaded automatically.

## Rebuilding the review

Edit the TeX in this directory and keep labels stable. Run the following commands here.

```sh
latexmk -pdf -halt-on-error superpolylogarithmic_lower_bound.tex
python3 generate.py
python3 test_explorer.py
python3 test_finite.py
python3 test_reader.py
```

Rebuilding needs Python 3.10 or later, Pandoc and Graphviz. Changes to TikZ figures also need pdfLaTeX, Latin Modern, TikZ and PyMuPDF. The reader test uses Python Playwright and Chromium. The generator reads the [Lean guide](../../revision/lean/README.md) and its source files to check declaration links. It never writes the paper or the proof.

The served copy is at `separating-words/review/ver2/` in the homepage repository. Use `python3 sync_reviewer.py /path/to/homepage --check` to compare the 14 served files. Omit `--check` to synchronize them in an existing checkout.
