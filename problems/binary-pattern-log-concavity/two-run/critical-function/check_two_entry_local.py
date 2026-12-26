"""Check the raised barrier using exactly the original score-123 trial boxes."""
from fractions import Fraction as Q
from check_single_local import proof, target
from grid_checks import compiled, evaluate


def check():
    with compiled("single_local.cpp") as exe:
        trials, boxes = proof(123, evaluate(exe, 123, 123))
    gap = Q(1)
    for t in trials:
        c, lo, hi = target(t.m, t.n)
        gap = min(gap, Q(81, 100000) - t.compare(c, c, lo, hi)[1])
    assert gap > Q(15, 10**6)
    print("PASS 70.125..200, column 123,", boxes, "boxes,", len(trials),
          "probes, raised barrier gap >", int(gap*10**6), "/ 10^6")


if __name__ == "__main__":
    check()
