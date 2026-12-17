"""Compare or copy the static reviewer files in an existing homepage checkout."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil


HERE = Path(__file__).resolve().parent
REVIEW_FILES = (
    "index.html", "app.js", "comments.js", "group-comments.js", "splitter.js",
    "styles.css", "graph.js", "graph.css", "data.js", "merge.svg", "pair-return.svg", "three-colors.svg",
    "superpolylogarithmic_lower_bound.tex", "superpolylogarithmic_lower_bound.pdf",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("homepage", type=Path, help="top directory of the homepage checkout")
    parser.add_argument("--check", action="store_true", help="compare without writing files")
    options = parser.parse_args()
    root = options.homepage.resolve()
    target = root / "separating-words" / "review" / "ver2"
    if not target.is_dir() or target.resolve() != target or not (root / "index.html").is_file():
        parser.error("Expected an existing homepage with a separating-words/review/ver2 directory.")
    if any(not (HERE / name).is_file() or (target / name).is_symlink() for name in REVIEW_FILES):
        parser.error("Check for a missing review file or a symlink at the destination.")
    data = json.loads((HERE / "data.js").read_text(encoding="utf-8")
                      .removeprefix("window.PROOF_DATA=").removesuffix(";\n"))
    if hashlib.sha256((HERE / "superpolylogarithmic_lower_bound.tex").read_bytes()).hexdigest() != data["sha256"]:
        parser.error("Run generate.py to refresh data.js before copying.")
    changed = [name for name in REVIEW_FILES if not (target / name).is_file()
               or (HERE / name).read_bytes() != (target / name).read_bytes()]
    if options.check and changed:
        raise SystemExit("Review files differ: " + ", ".join(changed))
    for name in changed:
        shutil.copyfile(HERE / name, target / name)
        print("Updated", name)
    print(f"{len(REVIEW_FILES)} review files match.")


if __name__ == "__main__":
    main()
