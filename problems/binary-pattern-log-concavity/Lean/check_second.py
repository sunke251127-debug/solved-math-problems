"""Recompute the critical brackets and signs in SecondSmall and SecondExamples.

Run with Python 3.10+ and the standard library. The moment check uses the
closed binomial sum over the number of dimers, independently of Lean's
recursive moment registers. Lean does not read this file or its output.
"""

from ast import literal_eval
from math import comb
from pathlib import Path
import re

DEN = 10**14
PATTERNS = Path(__file__).resolve().parent / "Patterns"


def first(p, j, a):
    """Numerator of the first correction at z = a / DEN, up to a positive factor."""
    # Masses x,y and weighted dimer counts u,v at two successive scores.
    single, double = p * DEN, a * DEN
    x, y, u, v = 1, single, 0, 0
    for _ in range(j - 1):
        x, y, u, v = y, single*y + double*x, v, single*v + double*(x+u)
    w = single*y + double*x
    t = single*v + double*(x+u)
    return (p+2)*x*y*w + 2*(j+1)*v*x*w - j*u*y*w - (j+2)*t*x*y


def isolate(p, j):
    """Find consecutive integers lo, hi with lo / DEN < root ≤ hi / DEN."""
    lo, hi = 0, DEN
    while first(p, j, hi) > 0:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if first(p, j, mid) > 0:
            lo = mid
        else:
            hi = mid
    return lo


def moments(p, k, a):
    """Total mass, cost and squared cost multiplied by 12 * DEN**(k//2)."""
    m = c = e = 0
    for q in range(k//2 + 1):
        # q dimers and r monomers in any order. Each monomer independently
        # contributes a uniform cost in 1,...,p. A dimer always costs p.
        r = k - 2*q
        weight = comb(k-q, q) * p**r * a**q * DEN**(k//2-q)
        mean2 = 2*q*p + r*(p+1)
        m += 12 * weight
        c += 6 * weight * mean2
        e += weight * (3*mean2**2 + r*(p**2-1))
    return m, c, e


def terms(k, triple):
    """Two increasing terms whose difference equals 24 m² times B."""
    m, c, e = triple
    s = k + 1
    plus = 12*s*k*e*m
    minus = 12*s*k*c*c + 3*s*(2*c+k*m)**2 + s*k*(k+2)*m*m
    return plus, minus


def totals(p, j, a):
    left, center, right = [moments(p, k, a) for k in (j-1, j, j+1)]
    lp, lm = terms(j-1, left)
    cp, cm = terms(j, center)
    rp, rm = terms(j+1, right)
    x, y, z = left[0]**2, center[0]**2, right[0]**2
    return 2*cp*x*z + lm*y*z + rm*x*y, 2*cm*x*z + lp*y*z + rp*x*y


def verify(p, j, candidate, positive):
    if not (1 <= p < j and j % 2 == 1):
        raise ValueError(f"Invalid parameters p={p}, j={j}")
    a = isolate(p, j)
    if a != candidate:
        raise ValueError(f"Bracket at p={p}, j={j} starts at {a}/{DEN}, got {candidate}/{DEN}")
    pl, ml = totals(p, j, a)
    pr, mr = totals(p, j, a+1)
    if not (pl > mr if positive else pr < ml):
        raise ValueError(f"Sign not certified at p={p}, j={j}")


def data(source, name):
    block = source.split(f"private def {name} :", 1)[1].split(":=", 1)[1].split("\ndef ", 1)[0]
    return literal_eval(re.sub(r"--.*", "", block).strip())


def cases():
    small = (PATTERNS / "SecondSmall.lean").read_text(encoding="utf-8")
    extra = (PATTERNS / "SecondExamples.lean").read_text(encoding="utf-8")
    rows = data(small, "smallData")
    for j, row in zip(range(3, 32, 2), rows, strict=True):
        for p, a in zip(range(1, j), row, strict=True):
            yield p, j, a, p > 1 or j <= 9
    for j, a in zip(range(33, 60, 2), data(extra, "twoData"), strict=True):
        yield 2, j, a, j <= 57
    pairs = re.findall(r"Check 3 (689|691) (\d+) \(10\^14\) (true|false)", extra)
    for expected, (score, a, sign) in zip((689, 691), pairs, strict=True):
        if (int(score), sign == "true") != (expected, expected == 689):
            raise ValueError(f"Check the stated score and sign for p=3, j={expected}")
        yield 3, expected, int(a), expected == 689


def main():
    positive = negative = 0
    for p, j, a, above in cases():
        verify(p, j, a, above)
        positive += above
        negative += not above
    print(f"{positive+negative} critical brackets checked: {positive} positive, {negative} negative.")


if __name__ == "__main__":
    main()
