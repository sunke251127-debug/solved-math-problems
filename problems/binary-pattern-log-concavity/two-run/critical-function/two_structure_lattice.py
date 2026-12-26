"""Check the lattice constants and all parameter boxes in 08-integral.md."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import sys

from grid_checks import compiled, evaluate
from two_structure_integral import constants as continuous_constants, exp_bounds


def lattice_constants():
    def lo(x):
        return exp_bounds(x)[0]

    def hi(x):
        return exp_bounds(x)[1]

    h = Q(".0064")
    gmin = 1-h/2
    gmax = 1+h/2+h*h/12
    assert Q(64,10000) == h
    assert 400/gmin**2 < 403
    assert gmax < Q("1.004") and 4-1-Q(".000401")+8/(hi(8)-1) > 3
    assert 1/(gmin*(1-1/lo(8))) < Q("1.005")
    assert Q(124)**2 > 13**2*(1+403*124**2*20**2*hi(20)/(lo(20)-1)**2)
    assert 32*13 / lo(24) < Q("1e-7")
    # log(sinh(x/2)/(x/2)) on |x|<=1, then Cauchy on |x|<=.032.
    b = Q(1,24)/(1-Q(1,80))
    assert b/(1-b) < Q(".05")
    assert Q(".1")/Q(".968")**2 < Q(".11")
    assert Q(".3")/Q(".968")**3 < Q(".34")
    assert Q(".055")+(Q(".501")+Q(".055")*4*h)**2*hi(Q(".013"))/2 < 1
    sigma = Q(".071")
    assert h*5 <= Q(".032")
    assert Q("1.1")**2 < 124*Q("1.97")*sigma**2
    assert (1+sigma)**2 / Q(".9998") < Q("1.15")
    assert (1-h*h)*(1-(3*h)**2/24)**2 > Q(".9999")
    assert (1-(1+sigma)**2*h*h)*(1-(3*h)**2/24)**2 > Q(".9999")
    assert Q("1.078")*hi(Q("33.01")*sigma) < 12
    assert (2*Q("1.08")*Q("1.078")**2
            *hi(8+Q("33.01")*sigma+Q(8,124))) < 10**5
    assert (1+gmax/3)/8 < Q(".17")
    assert 1+11*Q("1.005")*h < Q("1.08")
    assert Q("1.005")*gmax/10000 < Q(".00011")
    assert hi((gmax-1)*sigma+sigma**2*h**2)/(1-sigma) < Q("1.078")
    assert hi(h*Q(".09")) < Q("1.001")
    assert Q(".977") < 1-h*h-Q(".022")
    assert Q("1.97") < 1-h*h+Q(".977")
    assert Q(".17")+Q(1,6) < Q(".34")
    assert Q(".026")+Q("1.13")/6+h*h < Q(".25")

    # Finite rectangle, cotangent kernel, truncation and boundary terms.
    p = Q("1.15")*124
    moment = 64*(1+p/120+3*p**4/(60*59*58*57))
    assert moment < 7000
    horizontal = 4*moment*10**16/(lo(Q("62.8"))-1)
    vertical = 4*10**16*23**6/(1+22**2/p)**61
    tail = 10**16*Q(23,22)**6*p**4/(44*57)*(1+22**2/p)**-57
    assert horizontal + vertical + tail < Q("1e-6")/2
    p = Q(1240,4)
    large = 10**4*Q(34,33)**6*p**4/(66*57)*(1+33**2/p)**-57
    edge = 10**4*33*34**6/(1+33**2/p)**61
    assert large + edge < Q("1e-12")
    print("PASS lattice constants, moment and boundary bounds")


def main(jobs, negative=False):
    mode = ("negative",) if negative else ()
    expected = "NEGATIVE" if negative else "PASS"
    assert 1 <= jobs <= 4
    continuous_constants()
    lattice_constants()
    work = [(i, i+1) for i in range(8, 32)]
    work.extend((i, i+4) for i in range(32, 64, 4))
    assert [j for l, u in work for j in range(l, u)] == list(range(8, 64))
    with compiled("two_structure_lattice.cpp") as exe:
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
    print(expected, "lattice 8..64, panels", len(work), "leaves", total)
    print("PASS all lattice centers G > 0.08 without a neighboring-length hypothesis")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    if sys.argv[2:] not in ([], ["negative"]):
        raise SystemExit("usage: two_structure_lattice.py [jobs [negative]]")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2, bool(sys.argv[2:]))
