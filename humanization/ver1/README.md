# Version 1 · Fourth-root lower bound

This reader follows the fourth-root paper. [Choose a different review](../README.md).

Open **[index.html](index.html) from a local checkout** in a current browser. GitHub's file viewer shows the HTML source. If you use **Code → Download ZIP**, extract the folder first and keep its files together. The checked-in page works offline, including its mathematics, figure, graph and definitions.

The explorer takes its proof text, definitions and numbered statements from **[humanization/ver1/quasipolynomial_identities.tex](quasipolynomial_identities.tex)**. This working copy started byte-for-byte identical to the [paper at e10f995](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/e10f99533ff7d941e4407fb7ff2e659764dc6a09/quasipolynomial_identities.tex). It evolves independently. The generator neither reads nor updates the manuscript at the repository root.

## December 16 review

* Read the [working PDF](quasipolynomial_identities.pdf) or open the [hosted explorer](https://chen1088.github.io/separating-words/review/). The submitted paper is unchanged.
* See the [human input log](HUMAN_INPUT.md) for the suggestions behind the revision, what changed and which checks are recorded. Append future contributions there.
* Build the [separate Lean 4 project](lean/README.md) from `humanization/ver1/lean/`. The [verification report](lean/verification.txt) and [axiom list](lean/AXIOMS.md) describe the checks and the external group facts.

To see the shorter transfer, open [Lemma 2.8](https://chen1088.github.io/separating-words/review/#lem:pair-return) and follow **Used by** to Theorem 2.1. The diagram follows both runs along the same return path. Theorem 2.1 applies the entry lemma to ordered pairs. For the consequence about small images, start at [Lemma 2.10](https://chen1088.github.io/separating-words/review/#lem:small-image) and continue to [Theorem 15.2](https://chen1088.github.io/separating-words/review/#th:short-ranks).

[Proposition 15.3](https://chen1088.github.io/separating-words/review/#prop:rank-limit) explains why this range stops at the logarithmic endpoint.

Every numbered lemma, theorem, proposition and corollary has a **Lean declarations** list. The links come from the [review proof guide](lean/README.md#guide-to-the-proof) and point to the separate project. The guide identifies differences in scope between a manuscript statement and its formal use. Links to GitHub require a connection. The reader, mathematical text and diagrams work offline.

## Looking up a definition

Choose **Definitions** beside the search box to browse the blue cards in manuscript order. Type a term, notation, label or number to narrow the list. On a phone, open **Dependency graph** first. Each card has the same text and number as its entry in the [review PDF](quasipolynomial_identities.pdf). For example, **D1.2** is the second definition in Section 1. Definitions have their own counter so adding one leaves the theorem and lemma numbers unchanged.

To read Theorem 1.1, select the green **Sep** in its displayed inequality or expand **Definitions used** and choose **D1.2**. Follow the link to **D1.1** inside the popup to review the automaton model. Press **Esc** twice to return to the theorem, or choose **Open in reader** to check, flag or comment on the definition itself. The PDF bookmarks also list the definitions by section.

## First review

1. Start at **Theorem 1.1**. Click **1.2** in its proof to follow the two length bounds. Expand **Surrounding text** for the setup. The arrows at the top of the reader follow manuscript order. Browser Back and Forward retrace your selections.
2. Search for a number, title or TeX label such as `prop:control`. When a subsection and result share a number, the result comes first. **Review TeX** and **PDF** open the two local review files. **TeX line** links open the corresponding lines under `humanization/ver1/` on GitHub's `main`, which can lag behind local edits.
3. Click green symbols and underlined terms to open definitions. Follow links inside an overlay and press **Esc** to close one layer at a time. Click a numbered formula reference to jump to the display.
4. Check an entry after verifying it. Star an important one or flag one to revisit. Use **Starred nodes**, **Flagged nodes**, or searches such as `flagged 4` to resume. Marks are independent.
5. Choose **Comments**, write a note and select **Save comment**. To cover several results, choose **Comment on nodes**, select two or more nodes by clicking or searching, and choose **Save group comment**. Review and delete saved notes under **All comments**.

**Export manuscript comments** downloads `quasipolynomial_identities-comments.md`. Each group note appears once with its targets. The export identifies the review file, labels and source lines. It includes the TeX digest for each new note. Older notes remain exportable without a digest. You can attach it to an editing request such as “Apply these notes only to the TeX under humanization/ver1/, keep its labels, then regenerate and test the explorer.” **Open GitHub issue draft** opens a prefilled form. You decide whether to submit it.

Comments and marks live in the current browser profile. Reopen the same local path to resume. Export saved comments before moving the checkout, clearing browser data or sharing notes. The export includes saved comments only. Verification marks and unsaved drafts stay out of the file. The December 16 revision preserves flags, stars and comments. It keeps prior verification checks on unchanged entries. Revised entries require a new check. Old checks remain stored separately. Notes on retired entries stay available in **All comments** and in the export.

## Reading the graph

A solid arrow runs from a prerequisite to a result that uses it. Blue cards are definitions. Gray cards contain background text. Dotted arrows lead from these cards to the entries that use them. **Full DAG** condenses redundant arrows into paths. **Neighborhood** fits the selected entry and its direct connections into the panel. Switch back to **Full DAG** to recover the main layout. Hover over a card to trace arrows, drag to pan, and use **−**, **+** or **Fit graph to panel** to change scale. Drag the divider to resize the panes and double-click it to reset. The reader also lists direct neighbors by title under **Prerequisites** and **Used by**.

The graph combines explicit references with connections from the surrounding arguments. It is a reading guide. For example, the signed assertion of Proposition 8.1 has a separate **Proof 8.1a** card because Corollary 8.7 uses it before the positive assertion is proved. This reader identifier does not change the paper's numbering. Both proofs of Proposition 13.1 appear on its card. The abstract, overview, and some background passages can be read independently.

## Editing the review copy

1. Edit only `humanization/ver1/quasipolynomial_identities.tex`. In an editor or Overleaf, check the folder when choosing between the identically named files. Keep existing `\label{...}` values to preserve comment targets. For unlabeled passages, the explorer uses `text:` identifiers, some derived from headings.
2. Install Python 3.10 or later, Pandoc and Graphviz with `dot` on the command path. Only rebuilding requires these tools. The checked-in `merge.svg` and `pair-return.svg` are reused unless their TikZ pictures change. Regenerating a picture also requires pdfLaTeX with TikZ and Latin Modern, and the Python package `pymupdf`.
3. From the **repository root**, run the commands below. Substitute your Python launcher, such as `python3.11` or `py -3`, if needed.

```sh
python3 humanization/ver1/generate.py
python3 humanization/ver1/test_explorer.py
python3 humanization/ver1/test_finite.py
python3 humanization/ver1/lean/verify.py
```

4. Reload the page to see the new snapshot. For repeated edits, leave the following command running, refresh after each successful build and stop with Ctrl+C.

```sh
python3 humanization/ver1/generate.py --watch
```

5. To refresh the review PDF, compile inside the folder. Repeat pdfLaTeX if it reports that references have changed.

```sh
cd humanization/ver1
pdflatex -halt-on-error quasipolynomial_identities.tex
pdflatex -halt-on-error quasipolynomial_identities.tex
cd ../..
```

6. Run the tests again and commit the edited review TeX and PDF together with the regenerated `humanization/ver1/data.js` and any updated SVGs. The explorer tests check the source digest, proof attachment, numbered definitions, links, layouts and graph coverage. The separate finite checks cover every three-state table for the pair argument, all 65,536 four-state tables for two small-image examples, and prefix automata for binary words through length seven. The Lean digest check compares the proof sources with the replay report. Run the full Lean rebuild below for an independent check of the proofs.

When a statement changes number or title, update the matching row in the proof guide. Check its linked declaration names and line numbers. The generator checks each link against the local Lean sources. After changing Lean proofs, rebuild and replay them separately as described in [lean/README.md](lean/README.md#reproduce-the-verification).

For an optional desktop and mobile check, run `python3 humanization/ver1/test_reader.py` with Python Playwright and Chromium installed. The test uses a temporary loopback server, a fresh browser profile and synthetic comments. It blocks outside requests. Pass a local copy of the hosted reviewer as the first argument to check the same interactions there.

If a rebuild fails, the previous `data.js` remains readable. Check for changed labels, missing proofs or new environments in the TeX. The watch command monitors only the local review TeX. Run a fresh build after changing Python files, Lean source links or the proof guide.

## Publishing the reviewer

Run `python3 humanization/ver1/sync_reviewer.py /path/to/homepage-checkout --check` to compare the static files with `separating-words/review/` on the homepage. Omit `--check` to copy those files into an existing checkout. The script writes only the named reviewer assets and makes no commits. The public record and Lean sources remain here.

## Adding a definition

Place a titled definition near the first use of the term in the review TeX. Give it a unique, stable label and include the bookmark command.

```tex
\begin{definition}[Short title]\label{def:short-name}
\definitionmark
Define the object and its notation here.
\end{definition}
```

Use `Definition~\ref{def:short-name}` in a statement, proof or later definition to create a direct dependency. If a result uses the term implicitly, add `short-name` to its space-separated list in `DEFINITIONS_USED` in [generate.py](generate.py). A new definition needs at least one entry that uses it. For prose and math lookups, add phrase patterns to `ALIASES` or update `lookup` in [symbols.py](symbols.py). Limit ambiguous symbols to the relevant entries. The popup text comes directly from the numbered TeX definition.

Regenerate the page and PDF, run the tests, then open the new card and check **Used by**. If the manuscript structure changes, review `extract`, `USES` and `dependencies` in [generate.py](generate.py).
