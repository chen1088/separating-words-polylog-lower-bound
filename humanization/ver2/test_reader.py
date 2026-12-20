"""Optional headless review test. Run python3 test_reader.py [path/to/review]."""

import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from threading import Thread
from pathlib import Path
import shutil

from playwright.sync_api import sync_playwright, expect


class StaticFiles(SimpleHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass


def check_reader(browser, root, base, shots=None):
    context = browser.new_context(viewport={"width": 1390, "height": 900})
    page = context.new_page()
    page.set_default_timeout(5500)
    errors = []
    page.on("pageerror", lambda error: (errors.append(str(error)), print(error.stack, flush=True)))
    context.route("**/*", lambda route: route.continue_() if route.request.url.startswith(base) else route.abort())
    page.goto(base + "#lem:pair-return")
    assert not errors, errors
    at = page.locator

    def check_neighborhood():
        assert page.evaluate("""() => {
          const area = document.getElementById('graph-view').getBoundingClientRect();
          return [...document.querySelectorAll('[data-node-id]')].every(node => {
            const box = node.getBoundingClientRect();
            return box.top >= area.top - 1 && box.bottom <= area.bottom + 1 &&
                   box.left >= area.left - 1 && box.right <= area.right + 1;
          });
        }"""), "Neighborhood clipped in the map panel"
    expect(at("#entry-number")).to_have_text("Lemma 2.8")
    assert at('#proof img[src="pair-return.svg"]').evaluate("img => img.complete && img.naturalWidth > 0")
    assert "/main/revision/lean" in at("#lean-link").get_attribute("href")
    assert at("#history-link").get_attribute("href") == "https://github.com/chen1088/separating-words-polylog-lower-bound/commits/main/"
    assert "/main/humanization/ver2/superpolylogarithmic_lower_bound.tex#L" in at("#entry-line").get_attribute("href")
    at("#mode-focus").click()
    expect(at('[data-node-id="def:pair-table"]')).to_have_count(1)
    expect(at('[data-node-id="th:regularizer"]')).to_have_count(1)
    check_neighborhood()
    at("#lean-declarations summary").click()
    expect(at("#lean-declarations li a").first).to_have_text("pair_never_merges")
    assert "revision/lean/DFA/Regularizer.lean#L73" in at("#lean-declarations li a").first.get_attribute("href")
    if shots:
        shots.mkdir(parents=True, exist_ok=True)
        page.screenshot(path=shots / "pair.png")
    at('#statement [data-ref="def:pair-table"]').first.click()
    expect(at("dialog[open]")).to_have_count(1)
    page.keyboard.press("Escape")
    at("#connections summary").click()
    at('#connections [data-ref="th:regularizer"]').click()
    expect(at("#entry-number")).to_have_text("Theorem 2.1")
    expect(at('#proof [data-ref="lem:pair-return"]')).to_have_count(1)
    page.evaluate("""() => {
      const p = 'swp-polylog:ver2-review:';
      localStorage.setItem(p+'important:th:regularizer','1');
      localStorage.setItem(p+'verified:th:regularizer','1');
      localStorage.setItem(p+'verified:'+window.PROOF_DATA.sha256+':lem:threshold','1');
      localStorage.setItem(p+'comment:former', JSON.stringify({
        targets: [{entryId:'lem:unchanged',label:'Lemma 2.10',title:'Old proof'}],
        text:'Note on retired proof',date:'2026-12-12T00:00:00.000Z'
      }));
    }""")
    page.reload()
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "true")
    expect(at("#entry-verified")).not_to_be_checked()
    expect(at("#verification-count")).to_contain_text("1 of ")
    at("#entry-verified").check()
    page.reload()
    expect(at("#entry-verified")).to_be_checked()
    expect(at("#removed-comment-list")).to_contain_text("Note on retired proof")
    at("#comment-text").fill("Local test of the return path.")
    at("#comment-submit").click()
    page.reload()
    expect(at("#comment-list")).to_contain_text("Local test of the return path.")
    with page.expect_download() as saved:
        at("#comment-export").click()
    export = saved.value.path().read_text(encoding="utf-8")
    assert "Note on retired proof" in export and "Local test of the return path." in export
    assert "No source hash was recorded" in export and export.count(page.evaluate("PROOF_DATA.sha256")) == 2
    page.goto(base + "#th:short-ranks")
    expect(at("#entry-number")).to_have_text("Theorem 15.2")
    at("#lean-declarations summary").click()
    expect(at("#lean-declarations li a").first).to_have_text("short_word_ranks")
    expect(at('#proof [data-ref="lem:small-image"]')).to_have_count(1)
    if shots:
        page.screenshot(path=shots / "ranks.png")
    assert saved.value.suggested_filename.endswith("-ver2-comments.md")
    assert "humanization/ver2/superpolylogarithmic_lower_bound.tex" in export
    page.goto(base + "#lem:three-colors")
    expect(at("#entry-number")).to_have_text("Lemma 13.3")
    expect(at('#proof img[src="three-colors.svg"]')).to_be_visible()
    expect(at("#lean-declarations")).to_contain_text("paint")
    if shots:
        page.screenshot(path=shots / "three-colors.png")
    page.goto(base + "#ap:prop:quot")
    expect(at("#entry-number")).to_have_text("Proposition C.2")
    expect(at("#lean-declarations")).to_contain_text("alternating_quotients")
    page.goto(base + "#ap:th:diam")
    expect(at("#entry-number")).to_have_text("Theorem A.1")
    expect(at('#proof [data-ref="ap:lem:grow"]').first).to_have_count(1)
    if shots:
        page.screenshot(path=shots / "diameter.png")
    page.goto(base + "#th:short-ranks")
    expect(at("#entry-number")).to_have_text("Theorem 15.2")
    for w, h in [(1024,780), (768,960), (600,900), (390,844), (320,740)]:
        page.set_viewport_size({"width": w, "height": h})
        assert page.evaluate("""() => {
          const header = document.querySelector('.masthead');
          const last = document.getElementById('history-link').getBoundingClientRect();
          return header.scrollWidth <= innerWidth + 1 && last.right <= innerWidth
            && document.documentElement.scrollWidth <= innerWidth + 1;
        }"""), f"Overflow at {w}px"
    page.set_viewport_size({"width": 390, "height": 844})
    at("#reader-panel").evaluate("el => el.scrollTop = 0")
    if shots:
        page.screenshot(path=shots / "mobile-ranks.png")
    at("#mobile-graph").click()
    at("#mode-focus").click()
    expect(at('[data-node-id="lem:small-image"]')).to_have_count(1)
    check_neighborhood()
    at("#entry-search").fill("lem:pair-return")
    at("#search-results [role=option]").first.click()
    expect(at("#entry-number")).to_have_text("Lemma 2.8")
    expect(at("#reader-panel")).to_be_visible()
    expect(at('#proof img[src="pair-return.svg"]')).to_be_visible()
    if shots:
        page.screenshot(path=shots / "mobile-pair.png")
    at("#mobile-graph").click()
    check_neighborhood()
    if shots:
        page.screenshot(path=shots / "mobile-graph.png")
    at("#mode-full").click()
    page.goto(base + "#prop:rank-limit")
    expect(at("#entry-number")).to_have_text("Proposition 15.3")
    expect(at("#lean-declarations li a").last).to_have_text("prefix_rank_log")
    nodes = page.evaluate("PROOF_DATA.items.length")
    expect(at("[data-node-id]")).to_have_count(nodes)
    assert not errors, errors
    context.close()
    print(f"Passed offline tests for {root} ({nodes} nodes).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--screenshots", type=Path)
    args = parser.parse_args()
    handler = partial(StaticFiles, directory=str(args.root.resolve()))
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as http, sync_playwright() as pw:
        Thread(target=http.serve_forever, daemon=True).start()
        try:
            browser = pw.chromium.launch(executable_path=shutil.which("chromium"))
            base = f"http://127.0.0.1:{http.server_port}/"
            check_reader(browser, args.root, base, args.screenshots)
            browser.close()
        finally:
            http.shutdown()


if __name__ == "__main__":
    main()
