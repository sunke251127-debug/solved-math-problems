"""Direct archive checks for N(11), independent of the assembly generator."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import gzip

DATA = Path(__file__).resolve().parents[1] / "data"
ARCHIVE = "k11_F-F-6-6-6.bin.gz"


def product(z, w):
    # Coordinates in 1, u with u^2 = u - 1.
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c+b*d


def invariant(points):
    n = len(points)
    x0, y0 = map(sum, zip(*points))
    a = b = c = d = 0
    for x, y in points:
        z = (n*x-x0, n*y-y0)
        u = product(z, product(z, z))
        v = product(u, u)
        a += u[0]
        b += u[1]
        c += v[0]
        d += v[1]
    j6 = 4*(c*c+c*d+d*d)
    j3 = 4*(a*a+a*b+b*b)
    return j6, (j6+j3) % 2147483647


def index(name):
    with (DATA / name).open(encoding="ascii", newline="") as f:
        rows = [r for r in csv.DictReader(f) if r.get("k", "11") == "11"]
    table = {int(r["row"]): r for r in rows}
    assert len(table) == len(rows) and all(r["file"] == ARCHIVE for r in rows)
    return table


def main():
    all_rows = index("wide_join.csv")
    joint = index("long_join.csv")
    assert len(joint) == 651 and joint.keys() <= all_rows.keys()
    assert set(all_rows) == set(range(1, 35562))
    i6 = defaultdict(list)
    short = set()
    by_center = Counter()
    both = Counter()
    with gzip.open(DATA / "trees" / ARCHIVE, "rb") as inp:
        for i in range(1, 35562):
            line = inp.read(184)
            assert len(line) == 184
            pts = [(a,b-128) for a,b in zip(line[::2], line[1::2])]
            assert pts == sorted(set(pts)) and pts[0] == (0,0)
            j6, r = invariant(pts)
            i6[j6].append(i)
            short.add(r % 2**28)
            row = all_rows[i]
            assert int(row["short_key"]) == r
            key = row["center"] + "/" + row["first_slot"] + row["second_slot"]
            by_center[key] += 1
            if i in joint:
                assert int(joint[i]["angular_key"]) == j6
                both[key] += 1
        assert not inp.read(1)
    print("center/ports, all, joint")
    for k in sorted(by_center):
        print(k, by_center[k], both[k])
    pairs = sorted(v for v in i6.values() if len(v) > 1)
    print("row pairs with equal sixth-moment labels", pairs)
    assert len(i6) == 35555 and len(pairs) == 6
    assert len(by_center) == 16 and len(short) == 35561
    assert both == {"0/02":274, "0/03":377}
    print("joint rows", len(joint), "distinct low-28 labels", len(short))


if __name__ == "__main__":
    main()
