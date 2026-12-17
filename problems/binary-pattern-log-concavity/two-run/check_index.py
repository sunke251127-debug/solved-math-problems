"""Check the theorem index, local documentation links and the Lean test guide."""

from functools import lru_cache
from pathlib import Path
import re
from urllib.parse import unquote


@lru_cache(maxsize=None)
def anchors(path):
    """Explicit anchors and the simple heading fragments used by the guides."""
    body = path.read_text(encoding="utf-8")
    names = set(re.findall(r'<a (?:name|id)="([^"]+)"', body))
    for heading in re.findall(r"^#{1,6} +(.+)$", body, re.M):
        names.add(re.sub(r"[^\w -]", "", heading.lower()).strip().replace(" ", "-"))
    return names


def check_display_math(page, body):
    """Catch a lone $ or an unclosed block in displayed theorem statements."""
    start, fence = None, None
    for i, line in enumerate(body.splitlines(), 1):
        s = line.strip()
        if fence:
            if s.startswith(fence):
                fence = None
            continue
        if s.startswith(("```", "~~~")):
            fence = s[:3]
        elif s == "$":
            raise ValueError(f"Single dollar sign at {page}:{i}, use $$ for a display")
        elif s == "$$":
            start = i if start is None else None
    if start is not None:
        raise ValueError(f"Unclosed display math at {page}:{start}")


def links(page):
    body = page.read_text(encoding="utf-8")
    check_display_math(page, body)
    for text, link in re.findall(r"\[([^\]\n]*)\]\(([^)\n]+)\)", body):
        if "://" in link or link.startswith("mailto:"):
            continue
        target, _, fragment = link.partition("#")
        path = (page.parent / unquote(target)).resolve() if target else page
        if not path.is_file():
            raise ValueError(f"Broken link in {page}: {link}")
        if fragment and unquote(fragment) not in anchors(path):
            raise ValueError(f"Missing section in {page}: {link}")
        yield text, path


def check_declaration(text, path, audited):
    name = text.strip("`")
    if name not in audited:
        raise ValueError(f"Missing from Audit.lean: {name}")
    short = re.escape(name.rsplit(".", 1)[-1])
    if not re.search(rf"^(?:lemma|theorem) (?:\S+\.)?{short}(?=\s|$)",
                     path.read_text(encoding="utf-8"), re.M):
        raise ValueError(f"Missing declaration {name} in {path.name}")
    return name


def main():
    base = Path(__file__).resolve().parents[1]
    repo = base.parents[1]
    lean = base / "Lean"
    index = base / "RESULTS.md"
    guide = lean / "README.md"
    audit = (lean / "Audit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms (\S+)", audit, re.M))
    pages = {index, guide, repo / "README.md", repo / "README.zh-CN.md",
             *base.glob("*.md"), *(base / "two-run").rglob("*.md")}
    tests = set()
    count = 0
    for page in sorted(pages):
        seen = set()
        for text, path in links(page):
            count += 1
            if page in (index, guide) and text.startswith("`Patterns."):
                seen.add(check_declaration(text, path, audited))
            if page == guide and path.name.endswith("Test.lean"):
                tests.add(path)
        if page in (index, guide):
            if not seen:
                raise ValueError(f"No Lean declarations found in {page}")
            print(f"{page.relative_to(base)}: {len(seen)} audited declarations checked.")

    mismatch = tests.symmetric_difference(lean.glob("*Test.lean"))
    if mismatch:
        raise ValueError(f"Test guide differs from Lean test files: {sorted(mismatch)}")
    print(f"{len(pages)} pages, {count} local links and {len(tests)} Lean tests indexed.")


if __name__ == "__main__":
    main()
