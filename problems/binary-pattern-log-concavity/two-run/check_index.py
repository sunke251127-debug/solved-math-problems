"""Check the theorem index, local documentation links and the Lean test guide."""

import csv
import re
from datetime import date
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
from urllib.parse import unquote


@cache
def anchors(path):
    """Explicit anchors and the simple heading fragments used by the guides."""
    body = path.read_text(encoding="utf-8")
    names = set(re.findall(r'<a (?:name|id)="([^"]+)"', body))
    for heading in re.findall(r"^#{1,6} +(.+)$", body, re.MULTILINE):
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
                     path.read_text(encoding="utf-8"), re.MULTILINE):
        raise ValueError(f"Missing declaration {name} in {path.name}")
    return name


def contributions(path):
    """Use explicit IDs so links survive translation and later reordering."""
    body = path.read_text(encoding="utf-8")
    records = {}
    for entry in re.split(r'^<a name="', body, flags=re.MULTILINE)[1:]:
        key, _, detail = entry.partition('"></a>')
        if key.startswith("section-"):
            continue
        if key in records:
            raise ValueError(f"Duplicate contribution ID {key} in {path}")
        heading = re.search(r"^### (\d+) .*", detail, re.MULTILINE)
        if not heading:
            raise ValueError(f"No numbered contribution for {key} in {path}")
        tags = re.findall(r"\x60([A-F])\x60", heading[0])
        targets = re.findall(r"\]\(([^)\n]+)\)", detail)
        if not tags or not any(x.startswith("https://") for x in targets):
            raise ValueError(f"Missing classification or source for {key} in {path}")
        if not any(x.endswith(".md") and "://" not in x for x in targets):
            raise ValueError(f"Missing proof or comparison for {key} in {path}")
        stamps = re.findall(r"^\*\*(?:Assessment|本项判断) · (20\d\d-\d\d-\d\d)\*\*", detail, re.MULTILINE)
        if len(stamps) != 1:
            raise ValueError(f"Expected one dated assessment for {key} in {path}")
        stamp = date.fromisoformat(stamps[0])
        # Allow exactly the paired comparison pages to differ in language.
        targets = [x.replace("/review.zh-CN.md#", "/review.md#") for x in targets]
        # Translations may put the same maths in a different order.
        formulas = sorted(re.findall(r"\$([^$\n]+)\$", detail))
        records[key] = (heading[1], tags, targets, formulas, stamp)
    if not records:
        raise ValueError(f"Empty contribution register in {path}")
    if len({entry[0] for entry in records.values()}) != len(records):
        raise ValueError(f"Duplicate contribution number in {path}")
    return records


def review_index(path, records):
    """Each reassessed result occurs once, under the topic linked in its assessment."""
    body = path.read_text(encoding="utf-8")
    topic_by_id = {}
    for row in body.splitlines():
        match = re.match(r"^\| \[(\d+) · .+?\]\([^)]*/review(?:\.zh-CN)?\.md#r(\d+)\) \|", row)
        if not match:
            continue
        topic = match[1]
        if topic != match[2]:
            raise ValueError(f"Topic {topic} points elsewhere in {path}")
        for status, cell in enumerate(row.split("|")[2:4]):
            for number, key in re.findall(r"\[(\d+)\]\(#([\w-]+)\)", cell):
                if key in topic_by_id or key not in records or records[key][0] != number:
                    raise ValueError(f"Duplicate or mismatched entry {number} in {path}")
                topic_by_id[key] = (topic, status)
    for key, record in records.items():
        links = record[2]
        topics = [link.split("#r")[-1] for link in links if "/review.md#r" in link]
        expected = [topic_by_id[key][0]] if key in topic_by_id else []
        if topics != expected:
            raise ValueError(f"Review index and assessment disagree for {key} in {path}")
    return topic_by_id


def review_sections(page, records, index):
    """Compare each section's formulas, reference URLs and links back to statements."""
    text = page.read_text(encoding="utf-8")
    chunks = re.split(r'^<a name="(r\d+|scope)"></a>', text, flags=re.MULTILINE)
    sections = {}
    for key, body in zip(["intro", *chunks[1::2]], chunks[::2]):
        if key in sections:
            raise ValueError(f"Duplicate review section {key} in {page}")
        formulas = sorted(re.findall(r"\$\$([^$]+)\$\$|\$([^$\n]+)\$", body))
        urls = sorted(re.findall(r"\]\((https?://[^)\n]+)\)", body))
        if key.startswith("r"):
            entries = re.findall(r"\[(\d+)\]\([^)]+/CONTRIBUTIONS(?:\.zh-CN)?\.md#([\w-]+)\)", body)
            expected = [(records[k][0], k) for k, (topic, _) in index.items() if key == "r" + topic]
            if not expected or sorted(entries) != sorted(expected):
                raise ValueError(f"Review entries disagree for {key} in {page}")
        sections[key] = (formulas, urls)
    return sections


def check_translations(english, chinese, folder):
    en, zh = contributions(english), contributions(chinese)
    for key in sorted(en.keys() | zh.keys()):
        if en.get(key) != zh.get(key):
            raise ValueError(f"Check bilingual dates, classification, sources, proofs or formulas for {key}")
    index = review_index(english, en)
    if len(index) != 48 or index != review_index(chinese, zh):
        raise ValueError("The two review tables must identify the same 48 entries")
    if sum(status == 0 for _, status in index.values()) != 23:
        raise ValueError("Check the 23 retained and 25 split entries")
    if any(en[key][-1] < date(2026, 12, 19) for key in index):
        raise ValueError("A reassessed entry still has an earlier date")
    first = review_sections(folder / "review.md", en, index)
    second = review_sections(folder / "review.zh-CN.md", zh, index)
    if first != second:
        raise ValueError("Comparisons differ in their formulas or external sources")
    with (folder / "review-queries.tsv").open(encoding="utf-8", newline="") as log:
        queries = list(csv.DictReader(log, delimiter="\t"))
    topics = {topic for topic, _ in index.values()}
    if topics != {q["topic"] for q in queries} or any("r" + t not in first for t in topics):
        raise ValueError("Check topics in the query log, review notes and contribution tables")
    if len(queries) != 224 or any(not q["query"] or q["status"] not in
                                  {"returned", "empty", "timeout"} for q in queries):
        raise ValueError("Missing query or unexpected search status")
    print(f"{len(en)} bilingual contributions checked, including dates, references and formulas.")
    print(f"{len(index)} reassessments in {len(topics)} topics, {len(queries)} logged searches.")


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


def check_axis_guides(base):
    """Keep the formulas and linked Lean statements in the bilingual guides in sync."""
    for path in (
        base / "Lean" / "Axis",
        base / "Lean" / "Fifth",
        base / "Lean" / "Second",
        base / "Lean" / "Joint",
        base / "Lean" / "Contacts",
        base / "Lean" / "Turning",
        base / "Lean" / "LocalAxis",
        base / "Lean" / "Bulk",
        base / "Lean" / "LongPattern",
        base / "Lean" / "Uniform",
        base / "Lean" / "Ray",
        base / "Lean" / "Slope",
        base / "Lean" / "Ratio",
        base / "Lean" / "Space",
        base / "Lean" / "Recovery",
        base / "Lean" / "Permanent",
        base / "Lean" / "Champion",
        base / "Lean" / "ThreeBit",
        base / "Lean" / "HermiteRate",
        base / "Lean" / "Excess",
        base / "Lean" / "Cover",
        base / "Lean" / "ScoreBands",
        base / "Lean" / "FiniteAxis",
        base / "Lean" / "LowScores",
        base / "Lean" / "Third",
        base / "Lean" / "ThirdOptimal",
        base / "Lean" / "IntegerSearch",
        base / "Lean" / "CriticalOrder",
        base / "Lean" / "Barrier",
        base / "Lean" / "Peak",
        base / "Lean" / "ShortWords",
        base / "two-run" / "dimer-sign",
        base / "two-run" / "small-pattern-sign",
        base / "two-run" / "fixed-rate",
        base / "two-run" / "many-roots",
        base / "two-run" / "critical-function" / "04-discrete",
    ):
        def extract(suffix):
            content = path.with_name(path.name + suffix + ".md").read_text(encoding="utf-8")
            formulas = sorted(re.findall(r"\$\$([^$]+)\$\$|\$([^$\n]+)\$", content))
            statements = sorted(re.findall(r"`(Patterns\.[^`]+)`", content))
            return formulas, statements

        english = extract("")
        if not english[0] or english != extract(".zh-CN"):
            raise ValueError(f"Check bilingual formulas or Lean statements in {path.name}")
        print(f"{path.name}: {len(english[0])} bilingual formulas checked.")


def check_critical_table(base):
    """The 14-place brackets in the paper must be exactly the rows certified in Lean."""
    report = base / "two-run" / "critical-function" / "verification" / "critical.txt"
    lean = (base / "Lean" / "Patterns" / "AxisTable.lean").read_text(encoding="utf-8")
    rows = []
    for row in report.read_text(encoding="utf-8").splitlines()[1:]:
        p, j, a, b = (field.strip() for field in row.split("|"))
        if not all(re.fullmatch(r"\d+\.\d{14}", v) for v in (a, b)):
            raise ValueError(f"Expected 14 decimal places in {row}")
        rows.append((int(p), int(j), int(a.replace(".", "")), int(b.replace(".", ""))))
    table = lean.split("def table : List Row :=", 1)[1].split("def passes", 1)[0]
    entries = re.findall(r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", table)
    if not entries or [tuple(map(int, row)) for row in entries] != rows:
        raise ValueError("Critical-weight table differs from the Lean certificates")
    print(f"{len(rows)} critical-weight brackets matched to Lean.")


def check_fifth_table(base):
    """Match decimal weights and minimizing lengths to the actual Lean statements."""
    lean = base / "Lean"
    note = base / "two-run" / "critical-function" / "05-switches.md"
    row = re.compile(r"^\| (\d+(?:\.\d+)?) \| ([\d,]+) \| 无 \|$", re.MULTILINE)
    expected = [(Fraction(z), int(n.replace(",", "")))
                for z, n in row.findall(note.read_text(encoding="utf-8"))]
    proof = re.compile(r"^theorem (at_35|length_\d+)\b[^\n]*\n? *\(h\w+ : w\.z = (\d+(?:/\d+)?)\)"
                       r"\s*:\s*winners w = \{(\d+)\}", re.MULTILINE)
    certified = {}
    for filename in ("FifthExamples.lean", "FifthLengths.lean"):
        source = (lean / "Patterns" / filename).read_text(encoding="utf-8")
        for name, z, n in proof.findall(source):
            certified[name] = (Fraction(z), int(n))
    if len(expected) != 5 or sorted(certified.values()) != sorted(expected):
        raise ValueError("Fifth-score table differs from the Lean singleton theorems")
    entry = re.compile(r"^\| \$(\d+(?:\.\d+)?)\$ \| ([\d,]+) \| "
                       r"\[`Patterns\.Weighted\.Fifth\.Steps\.(\w+)`\]", re.MULTILINE)
    for guide in (lean / "Fifth.md", lean / "Fifth.zh-CN.md"):
        rows = entry.findall(guide.read_text(encoding="utf-8"))
        actual = [(Fraction(z), int(n.replace(",", ""))) for z, n, _ in rows]
        if actual != expected or [certified.get(name) for _, _, name in rows] != expected:
            raise ValueError(f"Check the minimizing lengths and theorem links in {guide.name}")
    print(f"{len(expected)} fifth-score minima matched to Lean and both guides.")


def check_slope_table(base):
    """Rebuild the six orientation-III brackets and match them to the proof and guides."""
    lean = base / "Lean"
    cases = ((5, 4), (5, 5), (6, 4), (6, 5), (7, 4), (7, 6))
    scale = 10**12
    expected = []
    for p, cutoff in cases:
        suffix = {5: "Five", 6: "Six", 7: "Seven"}[p]
        filename = f"Patterns/Slope{suffix}.lean"
        source = " ".join((lean / filename).read_text(encoding="utf-8").split())
        name = f"root{p}_{cutoff}"
        k = 5 if p == 5 else cutoff
        n = 2*k + p - 3
        center = f"word{p}_{k}"
        declaration = f"def {center} : Center := ⟨false,false,{p},0,{n},{k},"
        bracket = re.search(
            rf"theorem {name} : ∃ t ∈ Ioo \((\d+)/{scale}\) \((\d+)/{scale}\), "
            rf"Crossing {p} {cutoff} {center} t :=", source)
        if declaration not in source or not bracket:
            raise ValueError(f"Check center or crossing statement for {name}")
        q, hi = map(int, bracket.groups())
        left, mid, right = (comb(n, i) for i in (2*k-2, 2*k, 2*k+2))
        extra = (k-2)*(2*k-3)
        u, v = (k+1)*(mid**2-left*right), (k+1)*extra*right
        j = cutoff + (cutoff % 2 == 0)

        def difference(z):
            t = z/p**2
            a, b = 1, 1
            for _ in range(1, j):
                a, b = b, b + t*a
            ref = min(Fraction(cutoff+1, cutoff+2),
                      Fraction(j+1, j+2) * (1 - (j+1)*t**j/b**2))
            return (u - v*z)/mid**2 - ref

        if hi != q + 1 or not difference(Fraction(q, scale)) > 0 > difference(Fraction(hi, scale)):
            raise ValueError(f"Check exact signs for {name}")
        if v*(j+2)*p**2 <= 4*mid**2:
            raise ValueError(f"Insufficient descent for {name}")
        expected.append(
            f"| $({p},{cutoff})$ | $({k},{n})$ | $({left}+{extra}z,{mid},{right})$ | "
            f"$({u}-{v}z)/{mid**2}$ | ${q}$ | [`Patterns.Weighted.Slope.{name}`]({filename}) |")
    for guide in (lean / "Slope.md", lean / "Slope.zh-CN.md"):
        rows = [s for s in guide.read_text(encoding="utf-8").splitlines() if re.match(r"\| \$\(\d+,", s)]
        if rows != expected:
            raise ValueError(f"Check the affine witnesses in {guide.name}")
    print(f"{len(cases)} crossing intervals matched to Lean and both guides.")


def literal_rows(base, extra, limit):
    """Count overlaps by score and extra hits, conditioning only the last bit."""
    prefixes = {pat[:i] for pat in (base, extra) for i in range(len(pat))}
    edges = {}
    for state in prefixes:
        for bit in "01":
            s = state + bit
            target = max((p for p in prefixes if s.endswith(p)), key=len)
            edges[state, bit] = target, int(s.endswith(base)), int(s.endswith(extra))
    states = {("", 0, 0): 1}
    rows = {}
    for n in range(1, limit + 1):
        new = {}
        for (state, k, h), count in states.items():
            for bit in "01":
                target, a, b = edges[state, bit]
                key = target, k+a+b, h+b
                new[key] = new.get(key, 0) + count
                if bit == "1":
                    poly = rows.setdefault((n, k+a+b), {})
                    poly[h+b] = poly.get(h+b, 0) + count
        states = new
    return rows


def check_listed_lines(p, cutoff, lines, table):
    """Use the literal counts to verify the comparison at 200 and both switches."""
    for key, (a, b) in lines.items():
        k = key[-1]
        m = min(7, max(k, 5)) if p == 5 else cutoff
        target = "01", "0", m
        if key == target:
            continue
        u, v = lines[target]
        if not (u-200*v < a-200*b and v > b):
            raise ValueError(f"Check dominance at {(p, cutoff, key)}")
    if p == 5:
        for k, switch in ((5, Fraction(239239, 431)), (6, Fraction(355628, 53))):
            a, b = lines["01", "0", k]
            u, v = lines["01", "0", k+1]
            if not (b < v and a-b*switch == u-v*switch):
                raise ValueError(f"Check switch at {(p, cutoff, k)}")
    for k in ((5, 6, 7) if p == 5 else (cutoff,)):
        if (p, k) not in table:
            raise ValueError(f"Missing orientation-III line at {(p, k)}")


def check_line_guides(lean, table):
    expected = [f"| $({p},{k})$ | ${n}$ | $({a}-{b}z)/{d}$ |"
                for (p, k), (n, a, b, d) in sorted(table.items())]
    if len(expected) != 7:
        raise ValueError("Expected seven lines in the permanent minimum table")
    for guide in (lean / "Champion.md", lean / "Champion.zh-CN.md"):
        body = guide.read_text(encoding="utf-8")
        rows = [s for s in body.splitlines() if re.match(r"\| \$\(\d+,", s)]
        if rows != expected or not all(s in body for s in (r"\frac{239239}{431}", r"\frac{355628}{53}")):
            raise ValueError(f"Check gaps and switches in {guide.name}")
    print("Seven affine gaps and two rational switches checked against the original words.")


def check_permanent_table(base):
    """Recover the six rows from the original words at the remaining lengths."""
    def interval(scores):
        if not scores:
            return "—"
        lo, hi = scores[0], scores[-1]
        if scores != list(range(lo, hi+1)):
            raise ValueError(f"Permanent scores are not consecutive: {scores}")
        return f"${lo}$" if lo == hi else rf"${lo}\le k\le{hi}$"

    lean = base / "Lean"
    cases = ((5, 4), (5, 5), (6, 4), (6, 5), (7, 4), (7, 6))
    orientations = (("10", "01"), ("01", "10"), ("01", "01"), ("10", "10"))
    expected = []
    table = {}
    total = 0
    for p, cutoff in cases:
        j = cutoff + (cutoff % 2 == 0)
        lines = {}
        entries = []
        for short, (x, y) in orientations:
            splits = [literal_rows(short, x*(a+1) + y*(p-a+1), 35) for a in range(p+1)]
            if any(rows != splits[0] for rows in splits[1:]):
                raise ValueError(f"Split mismatch at {p}, {short}, {x}")
            scores = []
            for k in range(cutoff, 16):
                n = 2*k + int(short == "10") + p - 3
                left, mid, right = (splits[0][n, i] for i in (k-1, k, k+1))
                if set(left) != {0, 1} or set(mid) != {0} or set(right) != {0}:
                    raise ValueError(f"Check degrees at {(p, k, n, short, x)}")
                diff = (k+1)*left[1]*right[0]*(j+2)*p*p - 4*mid[0]**2
                if diff == 0:
                    raise ValueError(f"Tied slope at {(p, k, n, short, x)}")
                if diff > 0:
                    scores.append(k)
                    den = mid[0]**2
                    a = (k+1)*(den-left[0]*right[0])
                    b = (k+1)*left[1]*right[0]
                    lines[short, x, k] = Fraction(a, den), Fraction(b, den)
                    if (short, x) == ("01", "0") and (k in (5, 6, 7) if p == 5 else k == cutoff):
                        table[p, k] = n, a, b, den
            entries.append(scores)
        check_listed_lines(p, cutoff, lines, table)
        count = sum(map(len, entries)) * (p+1)
        total += count
        cells = [f"$({p},{cutoff})$", *map(interval, entries), f"${count}$"]
        expected.append("| " + " | ".join(cells) + " |")
    for guide in (lean / "Permanent.md", lean / "Permanent.zh-CN.md"):
        rows = [s for s in guide.read_text(encoding="utf-8").splitlines() if re.match(r"\| \$\(\d+,", s)]
        if rows != expected:
            raise ValueError(f"Check permanent failures in {guide.name} against {expected}")
    print(f"{total} permanent failures across six parameter pairs matched to both guides.")
    check_line_guides(lean, table)


def check_three_bit_ties(lean):
    """Recover the exact cleared differences directly from the two patterns."""
    def product(*factors):
        result = {0: 1}
        for factor in factors:
            out = {}
            for i, a in result.items():
                for j, b in factor.items():
                    out[i+j] = out.get(i+j, 0) + a*b
            result = out
        return result

    expected = []
    for k, n in ((3, 9), (5, 11)):
        first = literal_rows("10", "100", n+1)
        if first != literal_rows("10", "110", n+1):
            raise ValueError(f"Different three-bit splits at length {n+1}")
        left, mid, right = (first[n, i] for i in (k-1, k, k+1))
        a, b, c = (first[n+1, i] for i in (k-1, k, k+1))
        pos = product(a, c, mid, mid)
        neg = product(left, right, b, b)
        if max(pos) != max(neg) or pos[max(pos)] != neg[max(neg)]:
            raise ValueError(f"Missing slope tie at {(k, n)}")
        coeff = [pos.get(i, 0)-neg.get(i, 0) for i in range(max(pos))]
        if min(coeff) < 0 or not any(coeff):
            raise ValueError(f"Failed three-bit comparison at {(k, n)}")
        expected.append(f"| ${k}$ | ${n},{n+1}$ | \x60{', '.join(map(str, coeff))}\x60 |")
    for guide in (lean / "ThreeBit.md", lean / "ThreeBit.zh-CN.md"):
        rows = [s for s in guide.read_text(encoding="utf-8").splitlines() if re.match(r"\| \$\d+\$ \|", s)]
        if rows != expected:
            raise ValueError(f"Check the two three-bit comparisons in {guide.name}")
    print("Two three-bit slope ties and their cleared coefficients checked for both splits.")


def main():
    base = Path(__file__).resolve().parents[1]
    repo = base.parents[1]
    lean = base / "Lean"
    index = base / "RESULTS.md"
    guide = lean / "README.md"
    audit = (lean / "Audit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE))
    registers = repo / "CONTRIBUTIONS.md", repo / "CONTRIBUTIONS.zh-CN.md"
    check_translations(*registers, base / "two-run")
    check_examples(repo, base)
    check_critical_table(base)
    check_fifth_table(base)
    check_slope_table(base)
    check_permanent_table(base)
    check_three_bit_ties(lean)
    check_axis_guides(base)
    lean_guides = set(lean.glob("*.md"))
    pages = {index, *lean_guides, *registers, repo / "README.md", repo / "README.zh-CN.md",
             *base.glob("*.md"), *(base / "paper").glob("*.md"), *(base / "two-run").rglob("*.md")}
    tests = set()
    count = 0
    for page in sorted(pages):
        seen = set()
        for text, path in links(page):
            count += 1
            if (page == index or page in lean_guides) and text.startswith("`Patterns."):
                seen.add(check_declaration(text, path, audited))
            # Only the top-level Lean tests belong to the example index.
            # Patterns/*Test.lean may contain ordinary audited theorems.
            if page == guide and path.parent == lean and path.name.endswith("Test.lean"):
                tests.add(path)
        if page in (index, guide) or seen:
            if not seen:
                raise ValueError(f"No Lean declarations found in {page}")
            print(f"{page.relative_to(base)}: {len(seen)} audited declarations checked.")

    mismatch = tests.symmetric_difference(lean.glob("*Test.lean"))
    if mismatch:
        raise ValueError(f"Test guide differs from Lean test files: {sorted(mismatch)}")
    print(f"{len(pages)} pages, {count} local links and {len(tests)} Lean tests indexed.")


if __name__ == "__main__":
    main()
