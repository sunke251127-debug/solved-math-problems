"""Check local links and the named, audited Lean results in RESULTS.md."""

from pathlib import Path
import re


def main():
    base = Path(__file__).resolve().parents[1]
    index = (base / "RESULTS.md").read_text(encoding="utf-8")
    audit = (base / "Lean/Audit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms (\S+)", audit, re.M))
    seen = set()
    for text, link in re.findall(r"\[([^\]]+)\]\(([^)]+)\)", index):
        if "://" in link:
            continue
        path = base / link.split("#", 1)[0]
        if not path.is_file():
            raise ValueError(f"Broken link in RESULTS.md: {link}")
        if not text.startswith("`Patterns."):
            continue
        name = text.strip("`")
        if name not in audited:
            raise ValueError(f"Missing from Audit.lean: {name}")
        short = re.escape(name.rsplit(".", 1)[-1])
        if not re.search(rf"^(?:lemma|theorem) (?:\S+\.)?{short}(?=\s|$)",
                         path.read_text(encoding="utf-8"), re.M):
            raise ValueError(f"Missing declaration {name} in {path.name}")
        seen.add(name)
    if not seen:
        raise ValueError("No Lean declarations found in RESULTS.md")
    print(f"RESULTS.md: local links and {len(seen)} audited declarations checked.")


if __name__ == "__main__":
    main()
