# Version 1 · Fourth-root lower bound

[Revision 1 paper](../README.md) · [Review PDF](quasipolynomial_identities.pdf) · [Review TeX](quasipolynomial_identities.tex) · [All reviews](../../current/humanization/versions.html)

Open **[index.html](index.html) from a local checkout** in a current browser. GitHub's file viewer shows the HTML source. If you use **Code → Download ZIP**, extract the folder first and keep its files together. The checked-in page works offline, including its mathematics, figure, graph and definitions.

The explorer takes its proof text, definitions and numbered statements from **[rev1/humanization/quasipolynomial_identities.tex](quasipolynomial_identities.tex)**. This working copy started byte-for-byte identical to the [paper at e10f995](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/e10f99533ff7d941e4407fb7ff2e659764dc6a09/quasipolynomial_identities.tex). The annotated review and its Lean formalization are separate from the original paper.

## December 16 review

* Read the [working PDF](quasipolynomial_identities.pdf) or open the [hosted explorer](https://chen1088.github.io/separating-words/review/).
* See the [commit history](https://github.com/chen1088/separating-words-polylog-lower-bound/commits/main/) for changes to the review.
* Build the [separate Lean 4 project](lean/README.md) from `rev1/humanization/lean/`. The [verification report](lean/verification.txt) and [axiom list](lean/AXIOMS.md) describe the checks and the external group facts.

To see the shorter transfer, open [Lemma 2.8](index.html#lem:pair-return) and follow **Used by** to Theorem 2.1. The diagram follows both runs along the same return path. Theorem 2.1 applies the entry lemma to ordered pairs. For the consequence about small images, start at [Lemma 2.10](index.html#lem:small-image) and continue to [Theorem 15.2](index.html#th:short-ranks).

[Proposition 15.3](index.html#prop:rank-limit) explains why this range stops at the logarithmic endpoint.

Every numbered lemma, theorem, proposition and corollary has a **Lean declarations** list. The links come from the [review proof guide](lean/README.md#guide-to-the-proof) and point to the separate project. The guide identifies differences in scope between a manuscript statement and its formal use. Links to GitHub require a connection. The reader, mathematical text and diagrams work offline.

## Looking up a definition

Choose **Definitions** beside the search box to browse the blue cards in manuscript order. Type a term, notation, label or number to narrow the list. On a phone, open **Dependency graph** first. Each card has the same text and number as its entry in the [review PDF](quasipolynomial_identities.pdf). For example, **D1.2** is the second definition in Section 1. Definitions have their own counter so adding one leaves the theorem and lemma numbers unchanged.

To read Theorem 1.1, select the green **Sep** in its displayed inequality or expand **Definitions used** and choose **D1.2**. Follow the link to **D1.1** inside the popup to review the automaton model. Press **Esc** twice to return to the theorem, or choose **Open in reader** to check, flag or comment on the definition itself. The PDF bookmarks also list the definitions by section.

## First review

1. Start at **Theorem 1.1**. Click **1.2** in its proof to follow the two length bounds. Expand **Surrounding text** for the setup. The arrows at the top of the reader follow manuscript order. Browser Back and Forward retrace your selections.
2. Search for a number, title or TeX label such as `prop:control`. When a subsection and result share a number, the result comes first. **Review TeX** and **PDF** open the two local review files. **TeX line** links open the corresponding lines under `rev1/humanization/` on GitHub's `main`, which can lag behind local edits.
3. Click green symbols and underlined terms to open definitions. Follow links inside an overlay and press **Esc** to close one layer at a time. Click a numbered formula reference to jump to the display.
4. Check an entry after verifying it. Star an important one or flag one to revisit. Use **Starred nodes**, **Flagged nodes**, or searches such as `flagged 4` to resume. Marks are independent.
5. Choose **Comments**, write a note and select **Save comment**. To cover several results, choose **Comment on nodes**, select two or more nodes by clicking or searching, and choose **Save group comment**. Review and delete saved notes under **All comments**.

**Export manuscript comments** downloads `quasipolynomial_identities-comments.md`. Each group note appears once with its targets. The export identifies the review file, labels and source lines. It includes the TeX digest for each new note. Older notes remain exportable without a digest. **Open GitHub issue draft** opens a prefilled form. You decide whether to submit it.

Comments and marks live in the current browser profile. Reopen the same local path to resume. Export saved comments before moving the checkout, clearing browser data or sharing notes. The export includes saved comments only. Verification marks and unsaved drafts stay out of the file. The December 16 revision preserves flags, stars and comments. It keeps prior verification checks on unchanged entries. Revised entries require a new check. Old checks remain stored separately. Notes on retired entries stay available in **All comments** and in the export.

## Reading the graph

A solid arrow runs from a prerequisite to a result that uses it. Blue cards are definitions. Gray cards contain background text. Dotted arrows lead from these cards to the entries that use them. **Full DAG** condenses redundant arrows into paths. **Neighborhood** fits the selected entry and its direct connections into the panel. Switch back to **Full DAG** to recover the main layout. Hover over a card to trace arrows, drag to pan, and use **−**, **+** or **Fit graph to panel** to change scale. Drag the divider to resize the panes and double-click it to reset. The reader also lists direct neighbors by title under **Prerequisites** and **Used by**.

The graph combines explicit references with connections from the surrounding arguments. It is a reading guide. For example, the signed assertion of Proposition 8.1 has a separate **Proof 8.1a** card because Corollary 8.7 uses it before the positive assertion is proved. This reader identifier does not change the paper's numbering. Both proofs of Proposition 13.1 appear on its card. The abstract, overview, and some background passages can be read independently.

## Archived reader

The checked-in [reader](index.html) works without a build. The [original generators and tests](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/65603cb3cfb2eb2f5c13a52fd4ae4043f26bd448/humanization/ver1) are preserved in Git history. The [current browser test](../../current/humanization/test_reader.py) also checks navigation and separate marks and comments across the three readers.
