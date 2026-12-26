"""Check the complete finite-lattice parameter cover of 10-integral.md."""
from concurrent.futures import ThreadPoolExecutor
import sys

from grid_checks import compiled, evaluate


def main(jobs):
    assert 1 <= jobs <= 4
    work = [(i, i+1) for i in range(3, 32)]
    work.extend((i, i+4) for i in range(32, 64, 4))
    assert [j for l, u in work for j in range(l, u)] == list(range(3, 64))
    # Check the narrow transition boxes first.
    work.sort(key=lambda x: abs(x[0]-14))
    with compiled("two_structure_10.cpp") as exe:
        def panel(pair):
            l, u = pair
            line = evaluate(exe, l, u).strip()
            fields = line.split()
            assert fields[:4] == ["PASS", "3.5" if l==3 else str(l), str(u), "leaves"]
            assert fields[5::2] == ["attempts", "skip", "margin"]
            assert int(fields[4]) > 0 and float(fields[10]) > 0
            return line, int(fields[4])

        total = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line, leaves in pool.map(panel, work):
                total += leaves
                print(line, flush=True)
    print("PASS lattice 3.5..64, panels", len(work), "leaves", total)
    print("PASS p >= 55, k >= 124, G > .01")
    print("PASS lambda <= k^2/36, G <= 1, one-sided tests > -.25 and < -.001")
    print("PASS with lambda <= 2000 as well, 8 < t < 20 and left test < -.03")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
