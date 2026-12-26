"""Check the current review directly from disk in a fresh, offline browser."""

import argparse
from pathlib import Path
import shutil
from urllib.parse import parse_qs, unquote, urlparse

from playwright.sync_api import expect, sync_playwright

HERE = Path(__file__).resolve().parent
URL = (HERE / "index.html").as_uri()
REPO = "https://github.com/chen1088/separating-words-polylog-lower-bound"
PREFIX = "swp-polylog:ver3-review:"


def check_term_layout(page):
    """Exercise every dynamic layout, including crowded results in both graph modes."""
    problems = page.evaluate("""() => {
      const {proofGraph, items, edges} = PROOF_DATA;
      const terms = items.filter(i => ['Definition', 'Notation'].includes(i.kind));
      const users = new Map(terms.map(i => [i.id, []]));
      for (const {from, to} of edges) users.get(from)?.push(to);
      const problems = [];
      const onBox = ([a,b], [u,v,w,h]) =>
        Math.abs(Math.max(Math.abs(a-u) - w/2, Math.abs(b-v) - h/2)) < .01;
      function blocked([a,b], [c,d], [x,y,w,h]) {
        // Reject disjoint bounds first, then test the axis normal to the segment.
        if (x+w/2 < Math.min(a,c) || x-w/2 > Math.max(a,c) ||
            y+h/2 < Math.min(b,d) || y-h/2 > Math.max(b,d)) return false;
        return 2 * Math.abs((x-a)*(d-b) - (y-b)*(c-a)) <= w*Math.abs(d-b) + h*Math.abs(c-a);
      }
      function checkBoxes(fresh, all, owner) {
        for (const box of fresh) {
          const [x,y,w,h] = box;
          if (all.some(b => b !== box && Math.abs(x-b[0]) < (w+b[2])/2 + 4.9 &&
              Math.abs(y-b[1]) < (h+b[3])/2 + 4.9)) problems.push([owner, 'overlap']);
        }
      }
      for (const [owner, near] of Object.entries(proofGraph.focus)) {
        const refs = terms.filter(i => users.get(i.id).includes(owner));
        for (const board of [near, proofGraph.full]) {
          const full = board === proofGraph.full;
          const cards = TermLayout.place(board, owner, refs.length, full);
          const boxes = [...Object.values(board.nodes), ...cards];
          if (cards.length !== refs.length) problems.push([owner, full, 'wrong count']);
          checkBoxes(cards, boxes, owner);
          cards.forEach((card, i) => {
            const term = refs[i].id;
            const missing = users.get(term).filter(k => !board.nodes[k]);
            const extra = TermLayout.users(board, card, missing.length, boxes);
            const all = boxes.concat(extra);
            checkBoxes(extra, all, owner);
            const targets = users.get(term).map(k => board.nodes[k] || extra[missing.indexOf(k)]);
            const routes = TermLayout.routes(card, targets, all, full);
            if (routes.size !== targets.length) problems.push([owner, term, full, 'missing arrow']);
            for (const target of targets) {
              const points = routes.get(target).slice(1).split(' L').map(p => p.split(',').map(Number));
              if (!onBox(points[0], card) || !onBox(points.at(-1), target))
                problems.push([owner, term, full, 'detached arrow']);
              for (let j = 1; j < points.length; j++) {
                if (all.some(b => b !== card && b !== target && blocked(points[j-1], points[j], b)))
                  problems.push([owner, term, full, 'blocked arrow']);
              }
            }
          });
        }
      }
      return problems;
    }""")
    assert not problems, problems[:5]


def check_reader(browser):
    ctx = browser.new_context(viewport={"width": 1390, "height": 900}, offline=True)
    page = ctx.new_page()
    page.set_default_timeout(6000)
    errors = []
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.on("request", lambda req: errors.append(req.url) if req.url.startswith("http") else None)
    at = page.locator

    def go(key):
        page.goto(URL + "#" + key)
        page.wait_for_function("key => location.hash === '#' + key", arg=key)

    def search(query):
        at("#entry-search").fill(query)
        at("#search-results [role=option]").first.click()

    def node(key):
        return at(f'[data-node-id="{key}"]')

    def check_terms(key):
        # The visible cards must match exactly the source article's glossary references.
        assert page.evaluate("""key => {
          const {items, edges} = PROOF_DATA;
          const incoming = new Set(edges.filter(e => e.to === key).map(e => e.from));
          const terms = items.filter(i => incoming.has(i.id) && ['Definition', 'Notation'].includes(i.kind));
          const nodes = document.querySelectorAll('svg.proof-graph-viewport #definition-nodes .definition-node');
          const owner = document.querySelector('[data-node-id="' + key + '"]');
          return nodes.length === terms.length && terms.every((term, i) =>
            nodes[i].dataset.nodeId === term.id && nodes[i].parentElement.parentElement === owner.parentElement);
        }""", key), key

    def mark(key, kind):
        return at(f'[data-mark-id="{key}"][data-mark-type="{kind}"]')

    def check_links(term, owner):
        # Every direct use, including those outside the original neighborhood,
        # must have exactly one arrow attached to the correct two SVG boxes.
        assert page.evaluate("""([term, owner]) => {
          const wanted = new Set(PROOF_DATA.edges.filter(e => e.from === term).map(e => e.to));
          const paths = [...document.querySelectorAll('.definition-edge')];
          if (!wanted.has(owner) || paths.length !== wanted.size) return false;
          return paths.every(path => {
            const {from, to} = path.dataset;
            if (from !== term || !wanted.delete(to)) return false;
            const ends = [path.getPointAtLength(0), path.getPointAtLength(path.getTotalLength())];
            return [term, to].every((key, i) => {
              const node = document.querySelector('[data-node-id="' + key + '"]');
              const box = node.querySelector('.proof-graph-box').getBoundingClientRect();
              const p = ends[i].matrixTransform(path.getScreenCTM());
              return node.ownerSVGElement === path.ownerSVGElement && (!i || node.classList.contains('uses-term')) &&
                Math.abs(Math.max(box.left - p.x, p.x - box.right, box.top - p.y, p.y - box.bottom)) < 1;
            });
          });
        }""", [term, owner]), (term, owner)

    def graph_fits():
        assert page.evaluate("""() => {
          const panel = document.querySelector('#proof-view').getBoundingClientRect();
          return [...document.querySelectorAll('#proof-view [data-node-id]')].every(el => {
            const rect = el.getBoundingClientRect();
            return rect.top >= panel.top - 1 && rect.bottom <= panel.bottom + 1 &&
                   rect.left >= panel.left - 1 && rect.right <= panel.right + 1;
          });
        }"""), "Neighborhood is clipped"

    page.goto(URL)
    expect(at("#version-switch")).to_have_attribute("href", "versions.html")
    expect(at("#lean-link")).to_have_attribute("href", REPO + "/tree/main/current/lean")
    expect(at("#commits-link")).to_have_attribute("href", REPO + "/commits/main/")
    locations = page.evaluate("""() => Object.fromEntries(PROOF_DATA.items.map(
      ({id, number, page, line, proofPage, proofLine}) => [id, {number, page, line, proofPage, proofLine}]))""")

    def check_location(key, which):
        item = locations[key]
        number = item["proofPage" if which == "proof" else "page"]
        line = item["proofLine" if which == "proof" else "line"]
        expect(at(f"#{which}-page")).to_have_attribute("href", f"review.pdf#page={number}")
        expect(at(f"#{which}-line")).to_have_attribute(
            "href", f"{REPO}/blob/main/current/humanization/review.tex#L{line}")

    expect(at("#entry-number")).to_have_text("Theorem 1.1")
    check_location("th:separation", "entry")
    check_location("th:separation", "proof")
    expect(at('[data-node-id="th:bounds"]')).to_have_count(1)
    graph_fits()
    at('#statement [data-ref="def:balance"]').click()
    expect(at("dialog[open]")).to_have_count(1)
    at('dialog [data-ref="def:word-length"]').first.click()
    expect(at("dialog[open]")).to_have_count(2)
    page.keyboard.press("Escape")
    page.keyboard.press("Escape")
    at('#statement math [data-ref="def:word-length"]').first.press("Enter")
    expect(at("dialog h2")).to_have_text("Word length")
    page.keyboard.press("Escape")
    expect(at("#toggle-terms")).to_have_attribute("aria-expanded", "false")
    expect(at(".definition-node, .definition-edge")).to_have_count(0)
    node("th:separation").press("Enter")
    check_terms("th:separation")
    expect(at(".definition-node")).to_have_count(7)
    expect(at(".definition-edge")).to_have_count(0)
    # The most widely used definition has 59 lemma users and 12 other results.
    node("def:points").click()
    expect(at("#fit-uses")).to_have_text("Fit D2.7 · 71 uses")
    expect(at("#connections a[data-ref]")).to_have_count(71)
    expect(at('.uses-term[data-kind="Lemma"]')).to_have_count(59)
    check_links("def:points", "th:separation")
    graph_fits()
    node("def:balance").click()
    expect(at("#entry-number")).to_have_text("Definition D2.2")
    expect(at(".definition-edge")).to_have_count(3)
    expect(at("#fit-uses")).to_have_text("Fit D2.2 · 3 uses")
    expect(at("#connections a[data-ref]")).to_have_count(3)
    expect(at("#connections a[data-ref]").first).to_be_visible()
    expect(at("#linked-definition")).to_have_attribute("href", "#def:balance")
    expect(at("#return-to-result")).to_have_attribute("href", "#th:separation")
    check_links("def:balance", "th:separation")
    original = node("def:balance").bounding_box()
    at("#zoom-in").click()
    assert node("def:balance").bounding_box()["width"] > original["width"]
    check_links("def:balance", "th:separation")
    panel = at("#proof-view").bounding_box()
    x, y = panel["x"] + 8, panel["y"] + 8
    before = node("def:balance").bounding_box()
    page.mouse.move(x, y)
    page.mouse.down()
    page.mouse.move(x + 21, y + 17, steps=4)
    page.mouse.up()
    after = node("def:balance").bounding_box()
    assert abs(after["x"] - before["x"] - 21) < 1 and abs(after["y"] - before["y"] - 17) < 1
    check_links("def:balance", "th:separation")
    at("#zoom-fit").click()
    graph_fits()
    check_location("def:balance", "definition")
    at("#return-to-result").click()
    expect(at('#statement [data-ref="def:balance"].equation-flash').first).to_be_visible()
    at("#toggle-terms").click()
    expect(at(".definition-node, .definition-edge")).to_have_count(0)
    at("#mode-full").click()
    expect(at("#proof-view .proof-graph-node:not(.definition-node)")).to_have_count(185)
    # A selection must not recreate the full SVG. Checks and flags stay attached.
    first = node("th:separation").element_handle()
    node("th:separation").click()
    node("def:balance").click()
    node("lem:balance-code").dispatch_event("click")
    check_terms("lem:balance-code")
    expect(at(".definition-edge")).to_have_count(3)
    check_links("def:balance", "lem:balance-code")
    expect(node("def:balance")).to_have_attribute("aria-current", "true")
    node("lem:identity-minima").dispatch_event("click")
    check_terms("lem:identity-minima")
    expect(node("def:balance")).to_have_count(0)
    expect(at(".definition-edge")).to_have_count(0)
    expect(at("#definition-sources")).to_be_hidden()
    node("th:separation").dispatch_event("click")
    assert first.evaluate("el => el.isConnected")
    expect(at("#proof-view .proof-graph-node:not(.definition-node)")).to_have_count(185)
    expect(at(".definition-edge")).to_have_count(0)
    at("#mode-focus").click()
    node("th:separation").click()
    expect(at("#toggle-terms")).to_have_attribute("aria-expanded", "false")
    at('#connections summary').click()
    at('#connections [data-ref="th:bounds"]').click()
    expect(at("#entry-number")).to_have_text("Theorem 2.1")
    page.go_back()
    expect(at("#entry-number")).to_have_text("Theorem 1.1")
    search("8.24")
    expect(at("#entry-number")).to_have_text("Lemma 8.24")
    check_location("lem:orbit-root-solution", "entry")
    check_location("lem:orbit-root-solution", "proof")
    root_page = locations["lem:orbit-root-solution"]["page"]
    at("#lean-declarations summary").click()
    expect(at("#lean-declarations li")).to_have_count(3)
    expect(at("#lean-declarations li a").first).to_have_attribute(
        "href", REPO + "/blob/main/current/lean/SWP/S01Separation/Main.lean#L38")
    expect(at("#lean-declarations .local-source").first).to_have_attribute(
        "href", "../lean/SWP/S01Separation/Main.lean#L38")
    assert "Trials/Build.lean#L12" in at("#lean-declarations li:last-child a").first.get_attribute("href")
    expect(at("#proof [data-step]")).to_have_count(5)
    check_terms("lem:orbit-root-solution")
    expect(at(".definition-node")).to_have_count(8)
    graph_fits()
    owner = node("lem:orbit-root-solution").element_handle()
    # Marking a term, including an inactive one, must not navigate the graph.
    mark("def:orbit-solution", "verified").click()
    mark("def:orbit-solution", "important").press("Space")
    mark("def:orbit-solution", "revisit").click()
    expect(at("#entry-number")).to_have_text("Lemma 8.24")
    expect(at("#entry-verified")).not_to_be_checked()
    expect(at(".definition-edge")).to_have_count(0)
    expect(at("#verification-count")).to_have_text("1 of 626 verified")
    node("def:orbit-solution").press("Enter")
    expect(at("#entry-verified")).to_be_checked()
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "true")
    expect(at("#entry-revisit")).to_have_attribute("aria-pressed", "true")
    expect(at("#definition-users .proof-graph-node")).to_have_count(2)
    expect(at("#connections a[data-ref]")).to_have_count(9)
    expect(at("#fit-uses")).to_have_text("Fit D7.7 · 9 uses")
    node("lem:orbit-operands").hover()
    expect(at(".definition-edge.highlight")).to_have_attribute("data-to", "lem:orbit-operands")
    expect(at("#entry-number")).to_have_text("Definition D7.7")
    check_location("def:orbit-solution", "definition")
    at('#connections [data-ref="lem:orbit-key-control"]').hover()
    expect(at(".definition-edge.highlight")).to_have_attribute("data-to", "lem:orbit-key-control")
    expect(at(".traced-use")).to_have_attribute("data-node-id", "lem:orbit-key-control")
    at('#connections [data-ref="lem:orbit-restore"]').focus()
    expect(at(".traced-use")).to_have_attribute("data-node-id", "lem:orbit-restore")
    assert owner.evaluate("el => el.isConnected")
    check_links("def:orbit-solution", "lem:orbit-root-solution")
    at("#mode-full").click()
    expect(at("#definition-users .proof-graph-node")).to_have_count(0)
    check_links("def:orbit-solution", "lem:orbit-root-solution")
    at("#fit-uses").click()
    assert page.evaluate("""() => {
      const panel = document.getElementById("proof-view").getBoundingClientRect();
      return [...document.querySelectorAll(".uses-term, #definition-edges, #definition-sources")].every(el => {
        const box = el.getBoundingClientRect();
        return box.left >= panel.left && box.right <= panel.right &&
               box.top >= panel.top && box.bottom <= panel.bottom;
      });
    }"""), "Fitting uses clipped part of the diagram"
    at("#mode-focus").click()
    check_links("def:orbit-solution", "lem:orbit-root-solution")
    # Follow a result added only for this definition, then return via another dotted link.
    node("lem:orbit-operands").click()
    expect(at("#entry-number")).to_have_text("Lemma 8.21")
    check_links("def:orbit-solution", "lem:orbit-operands")
    node("lem:orbit-root-solution").click()
    at("#linked-definition").click()
    at('#connections [data-ref="lem:orbit-refinement"]').click()
    check_terms("lem:orbit-refinement")
    expect(at("#entry-number")).to_have_text("Lemma 7.33")
    check_links("def:orbit-solution", "lem:orbit-refinement")
    at("#linked-definition").click()
    expect(at("#entry-number")).to_have_text("Definition D7.7")
    at("#return-to-result").click()
    expect(at("#entry-number")).to_have_text("Lemma 7.33")
    expect(mark("def:orbit-solution", "verified")).to_have_attribute("aria-checked", "true")
    node("lem:orbit-root-solution").click()
    node("lem:orbit-tree-depth").click()
    check_terms("lem:orbit-tree-depth")
    expect(node("def:orbit-solution")).to_have_count(0)
    expect(at(".definition-edge, .uses-term, #definition-users .proof-graph-node")).to_have_count(0)
    expect(at("#fit-uses")).to_be_hidden()
    node("lem:orbit-root-solution").click()
    node("def:orbit-solution").click()
    expect(at("#entry-verified")).to_be_checked()
    page.reload()
    expect(at("#entry-verified")).to_be_checked()
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "true")
    expect(at("#entry-revisit")).to_have_attribute("aria-pressed", "true")
    search("8.24")
    node("def:orbit-solution").click()
    for kind in ("verified", "important", "revisit"):
        mark("def:orbit-solution", kind).click()
    expect(at("#entry-verified")).not_to_be_checked()
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "false")
    expect(at("#entry-revisit")).to_have_attribute("aria-pressed", "false")
    check_links("def:orbit-solution", "lem:orbit-root-solution")
    node("def:orbit-companion").click()
    expect(at("#entry-number")).to_have_text("Notation " + locations["def:orbit-companion"]["number"])
    at("#entry-important").click()
    expect(mark("def:orbit-companion", "important")).to_have_attribute("aria-pressed", "true")
    at("#entry-important").click()
    at("#group-compose-toggle").click()
    node("def:orbit-companion").click()
    expect(node("def:orbit-companion")).to_have_attribute("data-group-selected", "true")
    node("def:orbit-companion").click()
    at("#group-compose-toggle").click()
    at("#return-to-result").click()

    # Check local marks, separate old storage, retired labels, and drafts.
    page.evaluate("""prefix => {
      localStorage.setItem('swp-polylog:ver2-review:important:lem:orbit-root-solution','1');
      localStorage.setItem(prefix+'verified:former:lem:orbit-root-solution','1');
      localStorage.setItem(prefix+'comment:removed', JSON.stringify({
        targets:[{entryId:'lem:former',label:'Lemma 0.1',title:'Former entry'}],
        text:'Preserved comment', date:'2026-12-26T00:00:00.000Z'
      }));
    }""", PREFIX)
    page.reload()
    expect(at(".definition-node, .definition-edge")).to_have_count(0)
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "false")
    expect(at("#entry-verified")).not_to_be_checked()
    at("#entry-verified").check()
    at("#entry-important").click()
    at('#entry-revisit').click()
    at("#comment-text").fill("Check the third tree and the restored tests.")
    at("#comment-submit").click()
    page.reload()
    expect(at("#entry-verified")).to_be_checked()
    expect(at("#verification-count")).to_contain_text("1 of 626")
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "true")
    expect(at("#entry-revisit")).to_have_attribute("aria-pressed", "true")
    expect(at("#comment-list")).to_contain_text("third tree")
    expect(at("#removed-comment-list")).to_contain_text("Preserved comment")
    draft = at('#comment-list a[href*="/issues/new"]').first.get_attribute("href")
    assert draft.startswith(REPO + "/issues/new?")
    assert "third tree" in parse_qs(urlparse(draft).query)["body"][0]
    at("#group-compose-toggle").click()
    at('[data-node-id="lem:orbit-root-solution"]').click()
    at('[data-node-id="prop:orbit-split"]').click()
    expect(at("#group-count")).to_have_text("2 nodes selected")
    at("#group-text").fill("Check the cost of both branches.")
    at("#group-submit").click()
    expect(at("#group-notes")).to_contain_text("cost of both branches")
    with page.expect_download() as saved:
        at("#group-export").click()
    export = saved.value.path().read_text(encoding="utf-8")
    assert saved.value.suggested_filename == "review-ver3-comments.md"
    for value in ("Preserved comment", "third tree", "cost of both branches", "prop:orbit-split",
                  "current/humanization/review.tex", "proof line", f"PDF p. {root_page}", "No source hash was recorded"):
        assert value in export, value
    assert export.count(page.evaluate("PROOF_DATA.sha256")) == 3
    at("#group-notes-toggle").click()
    search("SWP.RootCitations.Appendix.separation")
    expect(at("#entry-number")).to_have_text("Theorem 1.1")
    search("checked flagged starred")
    expect(at("#entry-number")).to_have_text("Lemma 8.24")
    go("ext:outer-degree")
    expect(at("#entry-number")).to_have_text("External A.10")
    expect(at("#external-scope")).to_contain_text("Named axiom")
    expect(at("#proof-section")).to_be_hidden()
    go("th:bounds")
    check_location("th:bounds", "proof")
    expect(node("ext:bhk")).to_have_count(1)
    at('#proof [data-ref="ext:bhk"]').first.click()
    expect(at("#entry-number")).to_have_text("External A.17")
    expect(at("#external-scope")).to_contain_text("Explicit hypothesis")
    expect(at('#statement a.citation')).to_have_attribute(
        "href", "https://hexagonmath.org/pdf/2612.04299v2")
    expect(at("#proof-section")).to_be_hidden()
    go("eq:headline")
    expect(at('[data-equation-target="eq:headline"]')).to_be_in_viewport()
    go("ps:th:separation")
    expect(at("#proof-heading")).to_be_in_viewport()
    at("#open-contents").click()
    expect(at(".contents-dialog a")).to_have_count(11)
    at('.contents-dialog a[href="#reading-guide"]').click()
    expect(at("#entry-number")).to_have_text("Subsection 1.3")
    expect(at("#statement .branch").first).to_be_in_viewport()
    expect(at('[data-node-id="th:separation"]')).to_have_count(1)
    expect(at("#statement table tr")).to_have_count(7)
    expect(at("#statement .branch")).to_have_count(13)
    external = at('#statement .branch:has(a[data-ref="ext:bhk"])')
    expect(external.locator("a").last).to_have_attribute(
        "href", "review.pdf#page=" + str(locations["ext:bhk"]["page"]))
    expect(at("#statement table tr:has(strong) [data-symbol]")).to_have_count(2)
    expect(at("#statement")).to_contain_text("Table 1. Identity length")
    go("def:orbit-branches")
    expect(at("#entry-number")).to_have_text("Definition D7.5")
    at("#context summary").click()
    expect(at("#context")).to_contain_text("Table 2. The three trees and their cycle tests")
    expect(at("#context tr")).to_have_count(4)
    expect(at("#context tr").last.locator("td")).to_have_count(5)
    expect(at("#context table [data-symbol]")).to_have_count(3)
    at('#context [data-equation="tab:orbit-search"]').click()
    expect(at('#context [data-equation-target="tab:orbit-search"]')).to_be_in_viewport()
    at("#definitions-toggle").click()
    expect(at("#search-results [role=option]")).to_have_count(356)
    search("def:walk-energy")
    expect(at("#entry-title")).to_have_text("Quadratic penalties")
    expect(at(".definition-node, .definition-edge")).to_have_count(0)
    go("lem:orbit-record")
    check_terms("lem:orbit-record")
    expect(at(".definition-node")).to_have_count(31)
    term = at(".definition-node").last.get_attribute("data-node-id")
    node(term).click()
    check_links(term, "lem:orbit-record")
    go("ext:two")
    expect(at("#toggle-terms")).to_be_disabled()
    expect(at(".definition-node, .definition-edge")).to_have_count(0)
    go("lem:orbit-root-solution")
    expect(at("#entry-number")).to_have_text("Lemma 8.24")
    for w, h in [(1024, 780), (768, 960), (600, 900), (320, 740), (390, 844)]:
        page.set_viewport_size({"width": w, "height": h})
        assert page.evaluate("""() => document.documentElement.scrollWidth <= innerWidth + 1 &&
          document.querySelector('.masthead').scrollWidth <= innerWidth + 1 &&
          document.querySelector('#commits-link').getBoundingClientRect().right <= innerWidth + 1"""), w
    at("#mobile-graph").click()
    at("#zoom-fit").click()
    graph_fits()
    node("def:orbit-solution").click()
    expect(at("#map-panel")).to_be_visible()
    expect(at("#definition-sources")).to_be_visible()
    at("#linked-definition").click()
    expect(at("#reader-panel")).to_be_visible()
    expect(at("#entry-number")).to_have_text("Definition D7.7")
    at("#return-to-result").click()
    # The diagram should retain both endpoints when a preview opens in the other tab.
    at("#definition-links summary").click()
    at('#definition-links [data-ref="def:orbit-solution"]').click()
    at("dialog .dialog-footer button").first.click()
    at("#mobile-graph").click()
    expect(at(".definition-edge")).to_have_count(9)
    expect(node("def:orbit-solution")).to_be_in_viewport()
    check_links("def:orbit-solution", "lem:orbit-root-solution")
    node("lem:orbit-root-solution").click()
    node("lem:orbit-root-solution").click()
    expect(at("#toggle-terms")).to_have_attribute("aria-expanded", "false")
    node("lem:orbit-root-solution").click()
    check_terms("lem:orbit-root-solution")
    search("lem:common-list")
    expect(at("#entry-title")).to_have_text("A common list of moves")
    expect(at("#reader-panel")).to_be_visible()
    at("#mobile-graph").click()
    at("#zoom-fit").click()
    graph_fits()
    # Exercise every statement, proof and context passage. A wide equation may
    # scroll in its own box, but it must never widen the reader itself.
    at("#mobile-reader").click()
    for width in (1390, 390, 320):
        page.set_viewport_size({"width": width, "height": 840})
        issues = page.evaluate("""() => {
          const host = document.querySelector('#statement');
          const problems = [];
          for (const item of PROOF_DATA.items) {
            const panel = document.createElement('div');
            panel.innerHTML = [item.statement, item.proof, item.context].join(' ');
            host.replaceChildren(panel);
            if (panel.scrollWidth > host.clientWidth + 2) problems.push([item.id, "width"]);
            for (const math of panel.querySelectorAll('math')) {
              const box = math.getBoundingClientRect();
              if (box.height < 2 || box.width < 1) problems.push([item.id, "hidden formula"]);
            }
          }
          return problems;
        }""")
        assert not issues, (width, issues[:5])
    check_term_layout(page)
    assert not errors, errors
    ctx.close()


def check_versions(browser):
    """Serve the three local readers at one origin to test isolation without a server."""
    root = HERE.parents[1]
    folders = ("rev1", "rev2", "current")
    if not all((root / v / "humanization/index.html").is_file() for v in folders):
        return
    origin = "https://review.invalid/"
    errors = []

    def local(route):
        url = urlparse(route.request.url)
        path = (root / unquote(url.path.lstrip("/"))).resolve()
        if (url.netloc == "review.invalid" and path.is_file() and
                any(path.is_relative_to(root / v / "humanization") for v in folders)):
            route.fulfill(path=path)
        else:
            route.abort()

    ctx = browser.new_context(service_workers="block")
    ctx.route("**/*", local)
    page = ctx.new_page()
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.set_default_timeout(8000)
    at = page.locator
    page.goto(origin + "current/humanization/versions.html")
    expect(at("main article")).to_have_count(3)

    def choose(n, label):
        at(f'nav[aria-label="Version {n}"]').get_by_text(label, exact=True).click()

    # The same label occurs in all three papers.
    for n, folder in enumerate(folders, 1):
        choose(n, "Open reader")
        page.goto(f"{origin}{folder}/humanization/index.html#th:separation")
        expect(at("#entry-number")).to_have_text("Theorem 1.1")
        expect(at("#entry-verified")).not_to_be_checked()
        expect(at("#entry-important")).to_have_attribute("aria-pressed", "false")
        expect(at("#comment-list")).not_to_contain_text("Test note")
        at("#entry-verified").check()
        at("#entry-important").click()
        at("#comment-text").fill(f"Test note for v{n} only.")
        at("#comment-submit").click()
        expect(at("#comment-list")).to_contain_text(f"Test note for v{n} only.")
        assert f"/main/{folder}/humanization/" in at("#entry-line").get_attribute("href")
        assert f"/main/{folder}/" in at("#lean-declarations li a").first.get_attribute("href")
        at("#version-switch").click()

    for n, folder in enumerate(folders, 1):
        page.goto(f"{origin}{folder}/humanization/index.html#th:separation")
        expect(at("#entry-verified")).to_be_checked()
        expect(at("#entry-important")).to_have_attribute("aria-pressed", "true")
        for other in range(1, 4):
            assert (f"Test note for v{other} only." in at("#comment-list").inner_text()) == (n == other)
        at("#version-switch").click()

    choose(1, "Pair table")
    expect(at("#entry-number")).to_have_text("Lemma 2.8")
    page.goto(origin + "rev2/humanization/index.html#lem:three-colors")
    expect(at("#entry-number")).to_have_text("Lemma 13.3")
    at("#mode-focus").click()
    image = at('#proof img[src="three-colors.svg"]')
    expect(image).to_be_visible()
    image.evaluate("image => image.decode()")
    at("#version-switch").click()
    choose(3, "Lemma 8.24")
    expect(at("#entry-number")).to_have_text("Lemma 8.24")
    expect(at("#lean-declarations .local-source").first).to_have_attribute(
        "href", "../lean/SWP/S01Separation/Main.lean#L38")
    assert not errors, errors
    ctx.close()
    print("Checked version links, shared labels, separate marks and comments, and archived figures.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--browser", default=shutil.which("chromium"), help="path to Chromium or Chrome")
    args = parser.parse_args()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=args.browser)
        check_reader(browser)
        check_versions(browser)
        browser.close()
    print("Passed offline reader, dependency graph, annotation and mobile tests.")


if __name__ == "__main__":
    main()
