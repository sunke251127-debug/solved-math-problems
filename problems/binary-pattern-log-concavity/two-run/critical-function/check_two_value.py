"""Check both global endpoints and the three-length certificates independently."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from sys import argv
from check_single_value import one
from cutoff_value import solve as old_entry
from single_value import Band
from zeta_value import interval


def check_local(solutions):
    p = 381289
    count = 0
    data = Path(__file__).with_name("verification") / "two_audit.txt"
    for line in data.read_text(encoding="utf8").splitlines():
        if not line.startswith("row ") or not line.endswith(" -+"):
            continue
        fields = line.split()
        k, length = map(int, fields[1:3])
        lo = int(fields[-2])
        r = solutions[p, k][1]
        assert r.lengths == (length,)
        assert Q(lo, 10**14)*p*p < r.lo < r.hi < Q(lo+1, 10**14)*p*p
        count += 1
    assert count == 8


def main(jobs):
    items = [(p, k) for p in (381289, 381290, 10**6, 10**18) for k in range(116, 124)]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        solutions = dict(zip(items, pool.map(one, items)))
    for (p, k), (a, b) in solutions.items():
        assert a == old_entry(p, k, 7, True)
        if p == 381289:
            c, d = solutions[p+1, k]
            assert a.hi < c.lo and a.lo*(p+1)**2 > c.hi*p*p
            assert b.hi*(p+1)**2 < d.lo*p*p
        if k % 2 == 0:
            assert b.lo > solutions[p, k+1][1].hi
        if k < 122:
            assert b.hi < solutions[p, k+2][1].lo
        print(p, k, *[v for r in (a, b) for v in
                       (*interval(r.lo/(p*p), r.hi/(p*p), 14), *r.lengths)], flush=True)
    independent = Band(381289, 116).edge(-1, 4, True)
    reference = solutions[381289, 116][1]
    assert independent.lengths == reference.lengths == (8822756,)
    assert independent.lo < reference.hi and reference.lo < independent.hi
    check_local(solutions)
    print("PASS 32 intervals, 64 endpoint checks, 576 raw count polynomials,",
          "eight independent local enclosures, bisection")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main(int(argv[1]) if len(argv) > 1 else 3)
