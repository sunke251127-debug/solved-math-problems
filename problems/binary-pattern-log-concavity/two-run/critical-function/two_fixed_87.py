"""Recheck the intermediate columns of 14-low.md against the fixed odd target."""
from concurrent.futures import ThreadPoolExecutor
import sys

from grid_checks import compiled, evaluate


def main(jobs):
    assert 1 <= jobs <= 4
    work = [(k, m, ep, 70, 104) for k in range(123, 87, -1)
            for m, ep in ((0, 1), (1, 1), (1, 0), (2, 0))]
    assert len(work) == 36*4
    with compiled("two_fixed_87.cpp") as exe:
        def test(item):
            line = evaluate(exe, *item).strip()
            fields = line.split()
            assert fields[:7] == ["PASS", *map(str, item), "leaves"]
            assert fields[8::2] == ["attempts", "min"]
            assert int(fields[7]) > 0 and float(fields[11]) > 0
            return line, int(fields[7])

        total = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line, n in pool.map(test, work):
                total += n
                print(line, flush=True)
    print("PASS 88..123, four directions, cases", len(work), "leaves", total)
    print("PASS 70 <= lambda <= 104, p >= 200, 3r/32 <= x0 <= r/2, G > O_87")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(sys.argv) <= 2
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
