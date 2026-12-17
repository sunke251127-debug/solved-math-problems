"""Verify the Fibonacci saddle integral enclosures using only integer arithmetic."""

from fractions import Fraction
from math import comb
from pathlib import Path
import os
import subprocess
import tempfile


def legendre(n, r):
    """Return den^n P_n(2r/den-1), with den = 2^128."""
    den = 1 << 128
    a = 1
    b = 2*r-den
    for j in range(2, n+1):
        a, b = b, ((2*j-1)*(2*r-den)*b-(j-1)*den*den*a)//j
    return b


def gauss(n):
    # Isolate all n simple zeros in 0..1 by sign. The weights follow from
    # (1-t^2) P'_n(t) = n P_(n-1)(t) at a root t of P_n.
    den = 1 << 128
    cuts = [i*(den//1024) for i in range(1025)]
    points = []
    for lo, hi in zip(cuts, cuts[1:]):
        side = legendre(n, lo) > 0
        if side == (legendre(n, hi) > 0):
            continue
        while lo+1 < hi:
            mid = (lo+hi)//2
            if side == (legendre(n, mid) > 0):
                lo = mid
            else:
                hi = mid
        assert legendre(n, lo)*legendre(n, hi) < 0
        # Bound the derivative on [0,1] by the sum of the absolute
        # coefficients of the derivative of P_(n-1)(2x-1).
        err = sum(i*comb(n-1, i)*comb(n-1+i, i) for i in range(n))
        p = abs(legendre(n-1, lo))
        e = err*den**(n-2)
        assert p > e
        wlo = Fraction(4*lo*(den-hi)*den**(2*n-4), (n*(p+e))**2)
        whi = Fraction(4*hi*(den-lo)*den**(2*n-4), (n*(p-e))**2)
        row = []
        for a, b in ((Fraction(lo, den), Fraction(hi, den)), (wlo, whi)):
            u = int(a*2**52)
            assert 0 < u < 2**52 and a < b <= Fraction(u+1, 2**52)
            row.append(u)
        points.append(row)
    assert len(points) == n
    return points


def header(n):
    rows = [f"  {{{u}, {v}}}," for u, v in gauss(n)]
    return "static const int64_t nodes[][2] = {\n"+"\n".join(rows)+"\n};\n"


def examples():
    """Independent checks against exact adjacent minors of the word counts."""
    from verify_fibonacci_rows import explicit
    from verify_fibonacci_edge import mixed

    scale = 1 << 42
    u0 = 11514235250173
    assert (2*u0-3*scale)**2 < 5*scale**2 < (2*u0+2-3*scale)**2
    u, v = Fraction(u0, scale), Fraction(u0+1, scale)
    rows = []
    for k, n in [(200, 400), (200, 500), (200, 1000), (200, 2500), (200, 4000),
                 (200, 50000), (201, 411), (701, 1800), (1800, 2800), (7000, 10600)]:
        def sign(x, alpha, beta):
            t = Fraction(x, scale)
            return ((n-k)*t/(t+3-alpha)+n*t/(t+beta)
                    +(2*n-3*k)*t/(1-t)-k)
        # The saddle equation is increasing in x and in alpha, decreasing in beta.
        def find(alpha, beta):
            i, j = 0, scale
            while i+1 < j:
                m = (i+j)//2
                if sign(m, alpha, beta) < 0:
                    i = m
                else:
                    j = m
            return i, j
        a = find(v, u)[0]
        b = find(u, v)[1]
        count = explicit if k < 1000 else mixed
        l, m, r, s = (count(n, k+h) for h in (-1, 0, 1, 2))
        det = m*m*r*r+(k+1)*l*r**3-(k+2)*m**3*s
        target = k*scale*det//m**4
        assert 0 < a < b < scale and target >= 0
        rows.append(f"  {{{k}, {a}, {b}, {target}}},")
    return "static const int64_t examples[][4] = {\n"+"\n".join(rows)+"\n};\n"


def verify():
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    folder = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        dest = Path(temp) / ("fib_bulk.exe" if os.name == "nt" else "fib_bulk")
        (Path(temp) / "nodes.h").write_text(header(24)+examples(), encoding="ascii")
        subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                        "-Werror", "-Wconversion", "-I", temp,
                        str(folder / "fibonacci_bulk.cpp"), "-o", str(dest)], check=True)
        subprocess.run([str(dest)], check=True)


if __name__ == "__main__":
    verify()
