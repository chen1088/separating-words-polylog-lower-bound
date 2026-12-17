"""Check old links and isolation of reader notes using a local Chromium session."""

from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import shutil
from threading import Thread

from playwright.sync_api import expect, sync_playwright


class Files(SimpleHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass


def check(page, base):
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.route("**/*", lambda route: route.continue_()
               if route.request.url.startswith(base) else route.abort())
    page.set_default_timeout(8000)
    at = page.locator
    old_link = base + "index.html#lem:pair-return"
    page.goto(base + "index.html")
    expect(at("h1")).to_have_text("Separating words")

    # A hash change in the open selector and a fresh navigation must both work.
    page.goto(old_link)
    expect(at("#entry-number")).to_have_text("Lemma 2.8")
    expect(at("#version-switch")).to_contain_text("Version 1")
    at("#entry-verified").check()
    at("#entry-important").click()
    at("#comment-text").fill("Test note for v1 only.")
    at("#comment-submit").click()
    expect(at("#comment-list")).to_contain_text("Test note for v1 only.")

    at("#version-switch").click()
    expect(at("#version-switch")).to_contain_text("Version 2")
    page.goto(base + "ver2/index.html#lem:pair-return")
    expect(at("#entry-number")).to_have_text("Lemma 2.8")
    expect(at("#entry-verified")).not_to_be_checked()
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "false")
    expect(at("#comment-list")).not_to_contain_text("Test note for v1 only.")
    at("#comment-text").fill("Test note for v2 only.")
    at("#comment-submit").click()
    expect(at("#comment-list")).to_contain_text("Test note for v2 only.")
    at("#entry-revisit").click()

    at("#version-switch").click()
    expect(at("#version-switch")).to_contain_text("Version 1")
    page.goto(old_link)
    expect(at("#entry-verified")).to_be_checked()
    expect(at("#entry-important")).to_have_attribute("aria-pressed", "true")
    expect(at("#entry-revisit")).to_have_attribute("aria-pressed", "false")
    expect(at("#comment-list")).not_to_contain_text("Test note for v2 only.")
    expect(at("#comment-list")).to_contain_text("Test note for v1 only.")

    page.goto(base + "ver2/index.html#lem:three-colors")
    expect(at("#entry-number")).to_have_text("Lemma 13.3")
    at("#mode-focus").click()
    picture = at('#proof img[src="three-colors.svg"]')
    expect(picture).to_be_visible()
    picture.evaluate("image => image.decode()")
    if errors:
        raise RuntimeError(errors)


def main():
    files = partial(Files, directory=str(Path(__file__).resolve().parent))
    with ThreadingHTTPServer(("127.0.0.1", 0), files) as server, sync_playwright() as pw:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with pw.chromium.launch(executable_path=shutil.which("chromium")) as browser:
                check(browser.new_page(), f"http://127.0.0.1:{server.server_port}/")
        finally:
            server.shutdown()
    print("Passed both legacy link cases, version switching, independent notes and marks, and the new diagram.")


if __name__ == "__main__":
    main()
