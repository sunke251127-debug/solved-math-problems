"""Independent integer replay of the missing-pair proof by forward differences.

This file shares only the text of the subdivisions with split_symbolic.py.
Use plain Python 3.10+ without optimization. See the paper for why the
simplex of total degree at most six suffices on each unbounded part.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")

ZERO = (0,) * 6
UNITS = [tuple(int(j == i) for j in range(6)) for i in range(6)]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def vector(shape, positive, code, permutation, gaps):
    """An integer point from six gaps. Coordinate order is x,y,z,h,n,K."""
    record = {}
    prev = -1
    value = 0
    for at, key in enumerate(permutation):
        rank = "zmxyL".index(key)
        value += gaps[at] + int(rank < prev)
        record[key] = value
        prev = rank
    index = len(permutation)
    x, y = record["x"], record["y"]
    z = record["z"] if positive else -1
    n = gaps[index]
    index += 1
    if shape == 0:
        h = x + y - z + gaps[index]
    elif shape == 1:
        h = x + y - z - record["m"]
    else:
        h = record["m"] - z
    k = code if code < 5 else 2 * record["L"] - (3 if code == 5 else 2)
    return x, y, z, h, n, k


def boundary(code):
    # Coordinates x,y,z,h,n,K. Pick which one of x,y is identically zero.
    # The other row r is sorted with q and (in the two tails) L.
    names = "qrL" if code >= 5 else "qr"
    for zero in (0, 1):
        at = 1 - zero
        for n in (0, 1):
            for z in (-1, 0):
                for perm in permutations(names):
                    old = -1
                    start = [0, 0, z, -n, n, code if code < 5 else -2 - code % 2]
                    cols = [ZERO] * 6
                    direction = list(ZERO)
                    for key in reversed(perm):
                        slot = {"L": 5, "q": 3, "r": at}[key]
                        direction[slot] = 2 if key == "L" else 1
                        cols[perm.index(key)] = tuple(direction)
                    for i, key in enumerate(perm):
                        if old > names.index(key):
                            start = add(start, cols[i])
                        old = names.index(key)
                    for base, ds in fix(tuple(start), cols, True, code):
                        # h-r+z can still run from -1 upwards.
                        yield from boundary_sign(base, ds, at, z)


def boundary_sign(base, ds, at, z):
    if base[3] + z - base[at] < 0:
        for i, delta in enumerate(ds):
            if delta[3] > delta[at]:
                assert delta[3] - delta[at] == 1
                assert base[3] + z - base[at] == -1
                small = ds.copy()
                small[i] = ZERO
                yield from boundary_sign(base, small, at, z)
                yield add(base, delta), ds
                return
    yield base, ds


def parts(rim, code):
    if rim:
        yield from boundary(code)
        return
    for shape in range(3):
        for positive in (False, True):
            keys = list("xy")
            if positive:
                keys.append("z")
            if shape:
                keys.append("m")
            if code >= 5:
                keys.append("L")
            for perm in permutations(keys):
                # Which comparison signs are compatible with this order?
                test = {a: j for j, a in enumerate(perm)}
                lo, hi = sorted((test["x"], test["y"]))
                if test.get("z", -1) > lo:
                    continue
                if shape == 1 and test["m"] > hi:
                    continue
                if shape == 2 and not test.get("z", -1) < test["m"] < lo:
                    continue
                args = (shape, positive, code, perm)
                base = vector(*args, ZERO)
                directions = []
                for unit in UNITS:
                    row = vector(*args, unit)
                    vec = tuple(v - b for v, b in zip(row, base, strict=True))
                    assert min(vec) >= 0
                    directions.append(vec)
                yield from fix(base, directions, rim, code)


def fix(base, cols, rim, code):
    """Split free gaps until row types, minima and the exceptional rule are fixed."""
    x, y, _z, h, n, k = base
    if h < 1:
        check = [3]
    elif h + n < 3:
        check = [3, 4]
    elif not rim and n < 2 and not min(x, y):
        check = [4, 0 if x == 0 else 1]
    elif code >= 5 and k < code:
        check = [5]
    elif code <= 4 and x <= 2 + k // 2 and any(a[0] for a in cols):
        check = [0]
    elif code <= 4 and y <= 2 + k // 2 and any(a[1] for a in cols):
        check = [1]
    else:
        yield base, cols
        return
    for i, v in enumerate(cols):
        if any(v[j] for j in check):
            smaller = cols.copy()
            smaller[i] = ZERO
            yield from fix(base, smaller, rim, code)
            yield from fix(add(base, v), cols, rim, code)
            return


def cut(base, cols, tree):
    token = next(tree)
    if token == ".":
        yield base, [c for c in cols if c != ZERO]
        return
    j = int(next(tree))
    assert 0 <= j < 6
    if token == "s":
        zero = cols.copy()
        zero[j] = ZERO
        yield from cut(base, zero, tree)
        yield from cut(add(base, cols[j]), cols, tree)
    else:
        i = int(token)
        assert 0 <= i < 6 and i != j
        for slot in (j, i):
            new = cols.copy()
            new[slot] = add(cols[i], cols[j])
            yield from cut(base, new, tree)


def mode(k, x):
    # 0 means the coefficient two, 1 is a fixed small row,
    # 2 uses the upper branch with a varying x in the denominator.
    limit = (k + 4) // 2 if k <= 4 else (k + 3) // 2
    if x > limit:
        return 2
    if x == 0 or k >= 5:
        return 0
    return 1


def multiplier(x, case):
    return (1, x * (x + 1), x)[case]


def exact(a, b):
    result, rem = divmod(a, b)
    assert rem == 0
    return result


def pay(S, x, kind, u, v, k, q, h, scale, boundary):
    # All terms multiplied by a common positive S. The denominator of
    # c is cleared before either support or exterior charges are formed.
    t = q + 1
    dp = k * t + 2
    if k <= 4:
        m = (k + 2) // 4
        loss = exact(S * (x - m) * (2 * t * (x + m) - dp), t)
    else:
        loss = exact(S * ((dp - 4 * x * t) ** 2 - 4 * (t - 1) ** 2), 8 * t * t)
    if kind == 1:
        c = min(S, exact(loss, x + 1))
    elif kind == 2 and boundary and x >= q:
        c = exact(S * q, t)
    elif kind == 2:
        c = exact(S * (2 * t * (x - 1) - dp), 2 * t)
    else:
        c = 0
    a = 2 * S - (exact(c, x) if x else 0)
    support = exact(S, t) + max(0, exact(S, t) - exact(c, q))
    return (
        exact(a * u * max(0, h - v), h) + support * u - exact(loss - c * (x + 1), scale)
    )


def gap(point, rim):
    x, y, z, h, n, k = point
    q = h + n
    t = q + 1
    u = x - z
    v = y - z
    I = mode(k, x)
    J = mode(k, y)
    S = 8 * t * q * h * multiplier(x, I) * multiplier(y, J)
    f = S * (h + k + 2 - x - y) + exact(S * q * n * v, t * h)
    return (
        f
        - pay(S, x, I, u, v, k, q, h, h, rim)
        - pay(S, y, J, v, u, k, q, h, q, rim)
    )


@lru_cache(None)
def grid(dim, degree):
    """Parents for the simplex and an in-place Newton transform."""
    points = [(0,) * dim]
    ids = {points[0]: 0}
    parents = []
    for _ in range(degree):
        start = len(points)
        for i in range(start):
            for j in range(dim):
                v = points[i]
                w = v[:j] + (v[j] + 1,) + v[j + 1 :]
                if w not in ids:
                    ids[w] = len(points)
                    points.append(w)
                    parents.append((i, j))
    steps = []
    for j in range(dim):
        for r in range(1, degree + 1):
            for i in reversed(range(len(points))):
                v = points[i]
                if v[j] >= r:
                    steps.append((i, ids[v[:j] + (v[j] - 1,) + v[j + 1 :]]))
    return parents, steps


def signs(origin, cols, rim, counts):
    # Each min, max and row choice has a fixed affine branch on this part.
    x, y, z, h, n, k = origin
    assert min(x, y) >= z >= -1 and min(x, y, n) >= 0 and h >= 1 and n + h >= 3
    assert rim or min(x, y) > 0 or n >= 2
    for j in (0, 1):
        entries = [h + z - origin[j]] + [c[3] + c[2] - c[j] for c in cols]
        assert min(entries) >= 0 or max(entries) <= 0
        if k <= 4:
            assert all(c[5] == 0 for c in cols)
            assert origin[j] > 2 + k // 2 or all(c[j] == 0 for c in cols)
        else:
            assert all(c[5] % 2 == 0 for c in cols)
            large = mode(k, origin[j]) == 2
            assert all(2 * c[j] >= c[5] if large else 2 * c[j] <= c[5] for c in cols)
        if rim:
            assert all(c[j] >= c[3]+c[4] if origin[j] >= h+n
                       else c[j] <= c[3]+c[4] for c in cols)
        if mode(k, origin[j]) == 1:
            # The tests c<=1 and c<=q/t have fixed signs for p=1/t
            # in [0,1/4]. Their numerators are affine in p.
            r, m = origin[j], (k + 2) // 4
            for slope in (0, 1):
                at_zero = (r - m) * (2 * (r + m) - k) - (r + 1)
                at_quarter = 4 * at_zero - 2 * (r - m) + slope * (r + 1)
                assert at_zero * at_quarter >= 0
    deg = 4 + sum(mode(k, i) == 2 for i in (x, y))
    parents, steps = grid(len(cols), deg)
    values = [origin]
    for i, j in parents:
        values.append(add(values[i], cols[j]))
    val = [gap(a, rim) for a in values]
    for i, j in steps:
        val[i] -= val[j]
    counts["points"] += len(values)
    counts["parts"] += 1
    assert min(val) >= 0, (origin, cols, min(val))
    if val[0] == 0:
        counts["zero"] += 1
        assert not rim and origin == (1, 1, -1, 3, 0, 1)
        assert all(v > 0 for v in val[1 : 1 + len(cols)])


def main():
    codes = {}
    for line in (
        Path(__file__)
        .with_name("split_trees.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        key, code = line.split()
        assert key not in codes
        codes[key] = code
    counts = Counter()
    for rim in (False, True):
        for code in range(1, 7):
            tag = ("B" if rim else "A") + str(code)
            for i, (base, cols) in enumerate(parts(rim, code), 1):
                counts["roots"] += 1
                stream = iter(codes.pop(f"{tag}-{i}", "."))
                for orig, d in cut(base, cols, stream):
                    signs(orig, d, rim, counts)
                assert next(stream, None) is None
    assert not codes and counts["zero"] == 2
    print("Newton replay passed.", dict(counts))


if __name__ == "__main__":
    main()
