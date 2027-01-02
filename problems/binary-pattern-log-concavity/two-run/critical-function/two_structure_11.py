"""Check both finite-row covers of 11-integral.md."""
from concurrent.futures import ThreadPoolExecutor
import sys

from grid_checks import compiled, evaluate


def main(jobs, mode):
    assert 1 <= jobs <= 4
    ranges = [(88, 124), (34, 87)]
    assert [r for a,b in reversed(ranges) for r in range(a,b+1)] == list(range(34,125))
    assert mode in ("all", "high", "low")
    if mode == "high":
        ranges = ranges[:1]
    if mode == "low":
        ranges = ranges[1:]
    work = [(i, i+1, a, b) for a, b in ranges for i in range(3,36)]
    work.sort(key=lambda w: (w[2], abs(w[0]-15)))
    for a, b in ranges:
        assert sorted((l,u) for l,u,c,d in work if (c,d)==(a,b)) == [
            (l,l+1) for l in range(3,36)]
    with compiled("two_structure_11.cpp") as exe:
        def panel(item):
            l, u, a, b = item
            line = evaluate(exe, *item).strip()
            fields = line.split()
            assert fields[:7] == ["PASS", "3.5" if l==3 else str(l), str(u),
                                  "r", str(a), str(b), "leaves"]
            assert fields[8::2] == ["attempts", "skip", "margin"]
            assert int(fields[7]) > 0 and float(fields[13]) > 0
            return line, int(fields[7])

        total = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line, leaves in pool.map(panel, work):
                print(line, flush=True)
                total += leaves
    print("PASS lattice 3.5..36, panels", len(work), "leaves", total)
    print("PASS p >= 55, r ranges", ranges, "G > -2")
    print("PASS r >= 88 or lambda <= k^2/10, G > 0")
    print("PASS lambda <= k^2/20, G <= 1, 8 < t < 20, one-sided tests > -.26 and < -.025")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(sys.argv) <= 3
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2,
         sys.argv[2] if len(sys.argv)>2 else 'all')
