"""Independent checks for avoidance of an extra two-run pattern."""

from fractions import Fraction
from itertools import product
from math import comb


def row(base, start, p, top):
    """Build by inserting parts. L is free and M has weight min(i-1,p)."""
    m = [max(0, min(i-1, p)) for i in range(top + 1)]
    unit = [0] + [1] * top
    first = [u + v for u, v in zip(m, unit)] if base != start else m

    def attach(a, b):
        return [sum(a[i]*b[t-i] for i in range(t+1)) for t in range(top+1)]

    if base and not start:
        columns = [first]
    elif base:
        columns = [attach(unit, unit)]
    else:
        columns = [unit]
    for k in range(1, top//2 + 2):
        columns.append(attach(first if k == 1 and not base else m, columns[-1]))
    return columns


def joint_runs(base, start, p, top):
    """Expand T=x/(1-x(1+uU)) and then attach a possible initial zero run."""
    core = [[0]*(top//2 + 2) for _ in range(top+1)]
    core[1][0] = 1
    for n in range(2, top+1):
        core[n] = core[n-1].copy()
        for i in range(1, min(p, n-2)+1):
            for k, v in enumerate(core[n-i-1][:-1]):
                core[n][k+1] += v
    out = [line.copy() for line in core]
    for n in range(1, top+1):
        limit = n-1 if start else min(p, n-1)
        for i in range(1, limit+1):
            for k, v in enumerate(core[n-i][:-1]):
                out[n][k + (1-base)] += v
    return out


def check_rows():
    comparisons = centers = sharp = 0
    for base, start in product((0, 1), repeat=2):
        shift = int(base and not start)
        degree = int(base and start)
        offset = int(base != start)
        for p in range(1, 10):
            mat = row(base, start, p, 81)
            runs = joint_runs(base, start, p, 80)

            def mass(j):
                return 1 if j == 0 else (p+offset)*p**(j-1)

            for n in range(1, 81):
                t = n + 1 - offset
                values = [col[t] for col in mat]
                assert values == runs[n], (base, start, p, n)
                for k, b in enumerate(values):
                    assert (b > 0) == (n >= 2*k+base)
                    if not b or not k:
                        continue
                    a, c = values[k-1], values[k+1]
                    r, s = k+shift, k+degree
                    left = (s+1)*(t-s)*mass(r)**2*a*c
                    right = s*(t-s-1)*mass(r-1)*mass(r+1)*b**2
                    assert t > s and left <= right
                    assert s*b*b > (s+1)*a*c
                    centers += 1
                    sharp += left == right
                if n <= 10:
                    trans = "10" if base else "01"
                    for u in range(1, p+2):
                        extra = str(start)*u + str(1-start)*(p+2-u)
                        counts = [0]*len(mat)
                        for bits in product("01", repeat=n-1):
                            word = "".join(bits) + "1"
                            if extra not in word:
                                # The two different letters prevent self-overlap.
                                counts[word.count(trans)] += 1
                            comparisons += 1
                        assert counts == values, (base, start, u, p, n)
    print(f"Avoidance: {comparisons:,} word-pattern pairs, "
          f"{centers:,} supported comparisons and {sharp:,} ties in the finite correction.")


def boundary_check():
    """The first-column comparison allows an arbitrary nonnegative boundary."""
    total = 0
    for p in range(1, 7):
        for e in (Fraction(0), Fraction(1, 5), Fraction(1), Fraction(7, 3)):
            for t in range(2, 32):
                m = [max(0, min(i-1, p)) for i in range(t+1)]
                y = [0] + [x+e for x in m[1:]]
                for s in range(1, 4):
                    a = [0] + [comb(i-1, s-1) for i in range(1, t+1)]
                    b = [sum(a[i]*y[j-i] for i in range(j+1)) for j in range(t+1)]
                    c = sum(m[i]*b[t-i] for i in range(t+1))
                    if b[t]:
                        assert (s+1)*(t-s)*(p+e)*a[t]*c <= s*(t-s-1)*p*b[t]**2
                        total += 1
    print(f"Avoidance: {total:,} boundary cases, including nonintegral weights above one.")


if __name__ == "__main__":
    check_rows()
    boundary_check()
