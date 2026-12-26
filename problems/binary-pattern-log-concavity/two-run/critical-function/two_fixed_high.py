"""Recheck the entire high-score part of 14-low.md."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import sys

from axis_scale import odd_slope
from axis_bridge import odd
from grid_checks import compiled, evaluate


def main(jobs):
    assert 1 <= jobs <= 4
    for x in (70, 104):
        tangent = odd(87, Q(84)) - odd_slope(88, Q(84))*(x-84)/84
        assert tangent < Q(1078700-1353*x, 1000000) < 1
    assert odd_slope(88, Q(104)) > Q(13, 50)
    print("PASS tangent and upper slope")
    order = sorted(range(28, 84), key=lambda i: abs(i-49))
    with compiled("two_fixed_high.cpp") as exe:
        def panel(i):
            line = evaluate(exe, i, i+1).strip()
            f = line.split()
            assert f[0:3] == ["PASS", str(i), "leaves"]
            assert f[4::2] == ["calls", "nodes", "worst"]
            assert int(f[3]) > 0 and float(f[-1]) > 0
            return line
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            lines = dict(zip(order, pool.map(panel, order), strict=True))
    assert len(lines) == 56
    for i in range(28, 84):
        print(lines[i])
    print("PASS t=7..21, p>=200, lambda=70..104, k>=124, leaves",
          sum(int(s.split()[3]) for s in lines.values()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(sys.argv) <= 2
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
