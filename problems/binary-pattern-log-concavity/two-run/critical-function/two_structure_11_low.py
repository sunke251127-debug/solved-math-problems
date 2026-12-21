"""Odd-column tangent and polynomial verification for 11-integral-low.md."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import sys

from grid_checks import compiled, evaluate


def slope(k, lam):
    j = k if k % 2 else k+1
    a, b = 1, 1
    m, n = 0, 1
    for _ in range(2, j+1):
        a, b, m, n = b, b+lam*a, n, n+b+lam*m
    return F((j+1)**2 * lam**j * n, (j+2)*b**3)


def interval(k):
    l = max(x for x in range(12,104) if slope(k,x) < F(1,40))
    u = min(x for x in range(12,104) if slope(k,x) > F(13,50))
    assert 12 <= l < u <= 103
    return l, u


def main(jobs):
    assert 1 <= jobs <= 4
    work = []
    for k in range(87,33,-1):
        l,u = interval(k)
        for m,ep in ((0,1), (1,1), (1,0), (2,0)):
            work.append((k,m,ep,l,u))
    assert len(work) == 54*4
    assert F(2*1000-3,20000)-F(1,55*34) > F(3,32)
    with compiled("two_structure_11_low.cpp") as exe:
        def test(item):
            line = evaluate(exe,*item).strip()
            fields = line.split()
            assert fields[:7] == ["PASS", *map(str,item), "leaves"]
            assert fields[8::2] == ["attempts","min"]
            assert int(fields[7]) > 0 and float(fields[11]) > 0
            return line, int(fields[7])

        total = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line,n in pool.map(test,work):
                total += n
                print(line,flush=True)
    print("PASS 34..87, four directions, cases",len(work),"leaves",total)
    print("PASS 1/40 <= S <= 13/50, p >= 55, 3r/32 <= x0 <= r/2, G > O_j")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
