"""Check the analytic constants and all t,e,q boxes in 07-structure-integral.md."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
import sys

from grid_checks import compiled, evaluate


@lru_cache(None)
def exp_bounds(x):
    """Positive real x up to 64, Taylor sum through degree 200."""
    x = Q(x)
    assert 0 <= x <= 64
    s = term = Q(1)
    for i in range(1, 201):
        term *= x / i
        s += term
    return s, s + term * x / (201-x)


def constants():
    def lo(x):
        return exp_bounds(x)[0]

    def hi(x):
        return exp_bounds(x)[1]

    # Real-axis estimates, the central half weight, and the cubic pairing.
    a = 1 / (lo(8)-1)
    eta8 = 64*a*(1+a)
    assert a < Q(".00034") and eta8 < Q(".022")
    assert (3+8*a)**2 < 1 + 800*64 / hi(8)
    assert 124 / (9+8*a) > 13
    a20 = 1 / (lo(20)-1)
    assert 124**2 > 13**2*(1+400*124**2*400*a20*(1+a20))
    assert 32*13 / lo(26) < Q("1e-8")
    assert 1 / lo(60) < Q("1e-25")
    assert Q(9, 10)-Q(".45")**2/124 > Q(".892")
    assert Q(".8914")+Q(".415") < Q("1.313")
    assert 4 / (1+Q("1.96")**2/6)**2 < Q("1.5")
    assert 126*36*15000 < Q(".01") * Q("1.4")**123
    assert 4*Q(".997")**2*124**2 > Q("3.8")*127*125

    # Shift the frequency to the two edges of the strip.
    h = Q("1.1")
    sigma = Q(".071")
    assert h*h < 124*Q("1.97")*sigma**2
    assert 64*sigma < Q("4.55")
    assert (1+sigma)**2 < Q("1.15")
    assert (1+4*sigma/3)**2 / (1-sigma)**2 < Q("1.5")
    assert 1 / ((1-eta8)*(1-sigma)**2) < Q("1.5")
    b = Q("4.55")
    assert h*h*Q("1.5")*(hi(b)-1-b)/b**2 < 8
    assert 2*hi(8+33*sigma+Q(8,124)) / (1-sigma)**2 < 10**5
    theta = a*hi(8*sigma)
    assert theta < Q(".001")
    assert theta*((1+a)*32+8)/(1-theta) < Q(".026")
    assert 1/(1-sigma)+theta*(1+a)*64/(1-theta) < Q("1.13")
    assert Q(".026")+Q("1.13")/6 < Q(".25")
    assert hi(Q(".064")) < Q("1.067")
    assert hi(Q(".032")) < Q("1.033")

    # The exponential factor for all integer aliases uses pi > 3.14.
    p = Q("1.15")*124
    moment = 16*(1+p/120+p**3/(60*59*58))
    assert moment < 261
    aliases = 4*moment*10**16/(lo(Q("62.8"))-1)
    tail = Q(18,17)**4*p**3/(17*2*58)*(1+17**2/p)**-58 * 10**16
    assert aliases + tail < Q("1e-6")
    print("PASS rational bounds, half weight, strip, truncation and pairing")


def main(jobs, negative=False):
    mode = ("negative",) if negative else ()
    expected = "NEGATIVE" if negative else "PASS"
    assert 1 <= jobs <= 4
    constants()
    work = [(i, i+1) for i in range(8, 32)]
    work.extend((i, i+4) for i in range(32, 64, 4))
    assert [j for l, u in work for j in range(l, u)] == list(range(8, 64))
    with compiled("two_structure_integral.cpp") as exe:
        def one(pair):
            l, u = pair
            line = evaluate(exe, l, u, *mode).strip()
            fields = line.split()
            assert fields[:4] == [expected, str(l), str(u), "leaves"]
            assert fields[5::2] == ["attempts", "skip", "margin"]
            assert int(fields[4]) > 0 and float(fields[10]) > 0
            return line, int(fields[4])

        total = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line, leaves in pool.map(one, work):
                total += leaves
                print(line, flush=True)
    print(expected, "8..64, panels", len(work), "leaves", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    if sys.argv[2:] not in ([], ["negative"]):
        raise SystemExit("usage: two_structure_integral.py [jobs [negative]]")
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2, bool(sys.argv[2:]))
