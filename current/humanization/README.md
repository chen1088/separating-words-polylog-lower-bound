# Revision 3 proof review · December 26, 2026

Open [index.html](index.html) in a browser from a local checkout. The reader starts at **Theorem 1.1**. It works directly from disk, including the mathematics, dependency graph, glossary and comments. GitHub displays the source of the HTML file.

[Review PDF](review.pdf) · [Editable review TeX](review.tex) · [Lean guide](../lean/README.md) · [Main manuscript](../Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.pdf) · [All versions](versions.html)

## Reading a proof

- **Contents** opens the abstract, the proof tree, all eight sections and Appendix A. Select a section to see its entries in manuscript order.
- **Search** accepts a result number such as `8.24`, a title, a TeX label, or a Lean declaration. Use `starred`, `flagged`, `checked` and `unchecked` as filters. On a phone, open **Dependency graph** to search.
- **Neighborhood** shows direct prerequisites and uses. Arrows point from a prerequisite to the result that uses it. **Full DAG** shows all 168 internal results and 17 external inputs, omitting arrows already represented by longer paths. Drag to pan, use the zoom controls or Ctrl/Command + wheel to zoom, and use **Fit** to see the whole layout.
- **Click a result** to place its definitions and notation around it in the diagram. These blue nodes start hidden and move with the proof when you pan or zoom. Click the result again or use **Definitions** to hide them. Zoom in for titles on crowded diagrams.
- **Click a blue node** to draw dotted arrows to every result that directly uses the term. **Neighborhood** adds any missing results. The reader opens **Used by** with the same links in manuscript order. Hover or focus a result in either view to trace its arrow. Click the **Fit** button with the term number and use count to see them all. The node also offers **Read**, **PDF** and **TeX**.
- **Follow a shared definition** across results. For example, select D7.7 on [Lemma 8.24](index.html#lem:orbit-root-solution) to see its nine uses. Select Lemma 7.33 to keep D7.7 visible. Select Lemma 7.35 to hide it. The reader’s back link returns to the first marked occurrence in the result.
- **Glossary** lists 94 numbered definitions and 262 local notation entries. Numbers beginning with `D` are printed in the paper. Numbers beginning with `N` identify local notation in the reader. Select a green symbol for a preview. Follow a reference inside the preview to open another one. Escape closes the top preview.
- **PDF** links open the review copy at the statement or proof page. **TeX line** opens the corresponding line on the public repository’s `main` branch. **Lean declarations** provides GitHub links and local source files. Appendix A cards explain the role of each external input. See the [formalization scope](../lean/README.md#scope-of-the-formalization) for the assumptions behind the checked results.

Useful starting points include [the main theorem](index.html#th:separation), [the proof tree](index.html#reading-guide), [Lemma 8.24](index.html#lem:orbit-root-solution) and [the alternating diameter input](index.html#ext:bhk). An address ending in `#ps:th:separation` opens the deferred proof. An equation label such as `#eq:headline` opens its owning entry and highlights the equation.

## Recording a review

Every result, definition and notation node has three controls. Use the checkmark for **Verified**, the star for **Important** and the flag for **Revisit**. You can change a mark without opening the entry. The reader and diagram share the same marks.

A checkmark records your own review. Lean verification runs separately. Checks apply to the SHA-256 digest of the review TeX. Editing that source starts a fresh set of checks. Stars, flags and comments follow the TeX labels, so keep labels stable as you edit. Comments on removed entries remain available for export.

Use **Comments** for one entry. To review several together, choose **Comment on nodes**, select two or more cards in the graph or search results, and save. **All comments** collects the notes. **Export manuscript comments** downloads Markdown with the selected labels, source lines, PDF pages and source digests.

**Export before clearing browser storage, switching browsers or moving the checkout.** The reader stores notes in the current browser profile. Saving a note sends nothing to GitHub. **Open GitHub issue draft** sends the draft text to GitHub when clicked and leaves submission to you.

## Following the diameter argument

Open [Theorem 2.1](index.html#th:bounds) and follow its three incoming arrows. [Corollary 2.6](index.html#cor:unrestricted-diameter) gives the length in terms of alternating diameters. [A.17](index.html#ext:bhk) bounds these diameters. [Lemma 2.2](index.html#lem:transfer) carries the result over to arbitrary maps. Each card includes the corresponding Lean declaration.

## Editing the review copy

[review.tex](review.tex) is a separate, editable copy of the [standalone manuscript](../Superpolylogarithmic%20Lower%20Bound%20For%20the%20Separating%20Words%20Problem_v3.tex). The review uses the [theorem index](../lean/README.md#theorem-index) and the same Lean project. Changes stay in this directory until an editor transfers them to the main paper.

The checked-in reader needs no build. To regenerate it after editing, install Python 3.10 or later, the [paper's TeX tools](../README.md#building-the-pdf), Pandoc and Graphviz with `dot` on your path. The Python package `pypandoc-binary` can supply Pandoc. From the repository root, run

~~~sh
cd current/humanization
python generate.py
python test_explorer.py
~~~

On Windows, [rebuild.cmd](rebuild.cmd) runs the generator from any working directory. Run `.\current\humanization\rebuild.cmd` from the repository root. It uses the local Python environment in `current/humanization/build/venv` and Graphviz in `current/humanization/build/graphviz` when available. Other checkouts can use the same commands with Python, Pandoc and Graphviz on the system path.

Use `python generate.py --watch` to rebuild on save, then refresh the browser. The generator compiles the PDF and reads its counters and page locations, attaches each proof by `\proofid`, validates the citations and Lean links, and converts the manuscript to HTML and MathML. It caches graph layouts under `build/`. A failed validation leaves the last successful reader available. A change to a mathematical dependency needs a corresponding review of the Lean index.

`test_explorer.py` checks the saved reader with the Python standard library. For the optional browser tests, install Python Playwright and its Chromium browser. Run `python test_reader.py` or supply an installed Chrome executable with `--browser`. The tests use an isolated profile with the network disabled. In a complete checkout they also check the [version selector](versions.html), archived readers and separate review marks.
