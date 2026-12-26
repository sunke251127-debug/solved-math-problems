"""Cross-check the score-band solver with polynomial and automaton oracles."""

from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path

from score_band import (Center, TAGS, first_failure, newton_positive, pattern_bound,
                        reference, report, solve, tail)
from verify_dimer import evaluate, rows
from verify_wide import TYPES


def interpolation():
    # Every coefficient in a triangle matters, including those off the axes.
    for d in range(7):
        for i in range(d+1):
            for j in range(d-i+1):
                def term(x, y):
                    return comb(x, i)*comb(y, j)

                assert newton_positive(lambda x, y: 1+term(x, y), d)
                assert not newton_positive(lambda x, y: 1-term(x, y), d)
    assert not newton_positive(lambda x, y: x+y, 1)
    # A failed certificate must fall back to a proved finite limit.
    assert not tail("IV", 3, 5, Fraction(4), 7)
    assert pattern_bound("I", 1, 3, Fraction(3, 2), 4).cutoff == 1728
    assert pattern_bound("I", 1, 3, Fraction(9, 7), 4, False).cutoff == 1482
    for args in ((0, 1, 1, 1), (1, 4, 4, 3), (1, 3, 3, -1), (1, 1, 1, .1)):
        try:
            solve(*args)
        except ValueError:
            continue
        raise AssertionError(args)


def literal():
    checked = 0
    N = 35
    for tag, (base, bit, *_) in zip(TAGS, TYPES):
        for p in (1, 2, 4, 11):
            extra = bit + str(1-int(bit))*(p+1)
            hist = list(rows(base, extra, N))
            for z in (Fraction(7, 3), Fraction(35), Fraction(120)):
                oracle = [evaluate(h, N, z.numerator, z.denominator) for h in hist]
                for k in range(3, 8):
                    for D in (reference(p, k, z), Fraction(1)):
                        m = first_failure(tag, p, k, z, D)
                        found = next((n for n, b in enumerate(oracle, 1) if b[k] > 0 and
                                      (k+1)*(b[k]**2-b[k-1]*b[k+1]) < D*b[k]**2), None)
                        assert found == (m if m is not None and m <= N else None)
                        checked += 1
    return checked


def guide_examples(examples):
    """Match each published command to the exact optimizer and first failure."""
    base = Path(__file__).resolve().parents[1] / "Lean"
    for page in ("IntegerSearch.md", "IntegerSearch.zh-CN.md"):
        zh = "zh-CN" in page

        def label(centers, fallback):
            if not centers:
                return fallback
            c, = centers
            return f"{c.tag}{'，' if zh else ', '}$p={c.p},k={c.k},n={c.n}$"

        expected = []
        for args, result in examples.items():
            first = label(result.first, "无" if zh else "none")
            best = label(result.winners, "只有极限" if zh else "limit only")
            expected.append(f"| `{args}` | {first} | {best} |")
        lines = (base / page).read_text(encoding="utf-8").splitlines()
        assert expected == [line for line in lines if line.startswith("| `")], page


def cases():
    file = Path(__file__).with_name("critical-function") / "third_score.py"
    third = run_path(str(file))
    examples = {}
    count = 0
    for p, k, z in ((1, 1, 30), (1, 2, 0), (2, 3, 1), (1, 2, 5),
                    (1, 2, Fraction(637, 128)), (2, 3, 50), (3, 3, 500),
                    (1, 2, Fraction(4413436023838113249, 10**18)),
                    (2, 3, Fraction(45695533723655195862, 10**18))):
        result = solve(p, k, 3, z)
        direct = third["solve"](p, k, z)
        assert (result.reference, result.minimum) == (third["reference"](p, k, z), direct.infimum)
        assert (result.first[0].n if result.first else None) == direct.first_failure
        assert tuple(c.n for c in result.winners) == direct.minimizing_lengths
        assert all(c.tag == "IV" and c.p == p and c.k == 3 for c in result.winners)
        if z == Fraction(637, 128):
            examples[f"{p} {k} 3 {z}"] = result
        count += 1
    assert solve(1, 1, 1, 7).minimum == Fraction(-26, 3)
    a = solve(2, 4, 7, 35)
    assert a.reference == Fraction(-40474541, 14055223)
    assert a.minimum == Fraction(-13442540360813853185649139444894616898,
                                 4667813129178566746177674667493928121)
    assert a.first == (Center("IV", 2, 5, 461),)
    assert a.winners == (Center("IV", 2, 5, 913),)
    assert report(2, 4, 7, 35, a)["optimizers"][0]["n"] == 913
    b = solve(1, 4, 8, 120)
    assert b.first == (Center("III", 1, 5, 9),)
    assert b.winners == (Center("IV", 1, 5, 12),)
    c = solve(16, 5, 7, 55)
    assert c.minimum == c.reference and not c.winners and not c.first
    guide_examples({"1 4 8 120": b, "2 4 7 35": a, **examples, "16 5 7 55": c})
    # Exercise both paths at the same weight with a short residual p window.
    d = solve(1150, 2, 3, Fraction(1001, 1000))
    e = solve(1150, 2, 3, Fraction(1001, 1000), sieve=False)
    assert d[:4] == e[:4] and d.columns == 0 and e.columns > 0
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    interpolation()
    print(f"{literal()} first-failure comparisons with the suffix automaton.")
    print(f"{cases()} third-score comparisons, the fifth-score example and mixed bands verified.")
