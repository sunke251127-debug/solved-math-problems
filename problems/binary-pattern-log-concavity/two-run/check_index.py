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


def contributions(path):
    """Use explicit IDs so links survive translation and later reordering."""
    body = path.read_text(encoding="utf-8")
    dates = set(re.findall(r"\b20\d\d-\d\d-\d\d\b", body))
    if len(dates) != 1:
        raise ValueError(f"Expected one review date in {path}")
    records = {}
    for entry in re.split(r'^<a name="', body, flags=re.M)[1:]:
        key, _, detail = entry.partition('"></a>')
        if key.startswith("section-"):
            continue
        if key in records:
            raise ValueError(f"Duplicate contribution ID {key} in {path}")
        heading = re.search(r"^### (\d+) .*", detail, re.M)
        if not heading:
            raise ValueError(f"No numbered contribution for {key} in {path}")
        tags = re.findall(r"\x60([A-F])\x60", heading[0])
        targets = re.findall(r"\]\(([^)\n]+)\)", detail)
        if not tags or not any(x.startswith("https://") for x in targets):
            raise ValueError(f"Missing classification or source for {key} in {path}")
        if not any(x.endswith(".md") and "://" not in x for x in targets):
            raise ValueError(f"Missing proof or comparison for {key} in {path}")
        # Translations may put the same maths in a different order.
        formulas = sorted(re.findall(r"\$([^$\n]+)\$", detail))
        records[key] = (heading[1], tags, targets, formulas)
    if not records:
        raise ValueError(f"Empty contribution register in {path}")
    return dates, records


def check_translations(english, chinese):
    date_en, en = contributions(english)
    date_zh, zh = contributions(chinese)
    if date_en != date_zh:
        raise ValueError("Review dates differ")
    for key in sorted(en.keys() | zh.keys()):
        if en.get(key) != zh.get(key):
            raise ValueError(f"Check bilingual classification, sources, proofs or formulas for {key}")
    print(f"{len(en)} bilingual contributions checked, including references and formulas.")


def check_examples(repo, base):
    """Compare the mathematics of the bilingual front tables and worked example."""
    def extract(suffix):
        home = (repo / f"README{suffix}.md").read_text(encoding="utf-8")
        top, end, _ = home.partition('<a name="comparisons">')
        rows = [sorted(re.findall(r"\$([^$]+)\$", line))
                for line in top.splitlines() if line.startswith("| [")]
        if not end or not rows:
            raise ValueError(f"Missing results table or comparisons anchor in README{suffix}.md")
        example = (base / f"matchings{suffix}.md").read_text(encoding="utf-8")
        formulas = sorted(re.findall(r"\$\$([^$]+)\$\$|\$([^$\n]+)\$", example))
        return rows, formulas

    en, zh = extract(""), extract(".zh-CN")
    if en != zh:
        raise ValueError("Check bilingual formulas in the results tables or matching example")
    print(f"{len(en[0])} bilingual result rows and the path matching example checked.")


def main():
    base = Path(__file__).resolve().parents[1]
    repo = base.parents[1]
    lean = base / "Lean"
    index = base / "RESULTS.md"
    guide = lean / "README.md"
    audit = (lean / "Audit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms (\S+)", audit, re.M))
    registers = repo / "CONTRIBUTIONS.md", repo / "CONTRIBUTIONS.zh-CN.md"
    check_translations(*registers)
    check_examples(repo, base)
    pages = {index, guide, *registers, repo / "README.md", repo / "README.zh-CN.md",
             *base.glob("*.md"), *(base / "paper").glob("*.md"), *(base / "two-run").rglob("*.md")}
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
