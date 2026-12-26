"""07-literature.md 的两个复核。所有比较用有理数或整数。"""
from fractions import Fraction as Q
from math import comb


# 03-window-full.md 的长串分支。脚本另核实首个变号的奇列。
TRIGGERS = {1: 3, 2: 5, 3: 7, 4: 9, **dict(enumerate((
    15, 17, 19, 19, 21, 23, 25, 27, 29, 31, 33, 33, 35, 37,
    39, 41, 43, 45, 45, 47, 49, 51, 53, 55, 57, 59, 59), 8))}


def column(i, t):
    a = [comb(i-g, g)*t**g for g in range(i//2+1)]
    return sum(a), sum(g*w for g, w in enumerate(a))/sum(a)


def correction(p, j, t):
    h, k, l = (column(i, t)[1] for i in range(j-1, j+2))
    return p+2+2*(j+1)*k-j*h-(j+2)*l


def long_columns():
    assert sorted(TRIGGERS) == [1, 2, 3, 4] + list(range(8, 35))
    print("P j K1 K2 test_lambda_above_first_root")
    for p, j in TRIGGERS.items():
        assert j % 2 and j > p
        t = Q(j*j, 5)
        assert correction(p, j, t) > Q(97, 100)
        c = column(j, t)[0]
        assert Q(j+1, j+2)*(1-(j+1)*t**j/c**2) < -Q(8, 100)
        lo, hi = t, 4*t
        assert correction(p, j, hi) < 0
        for _ in range(24):
            mid = (lo+hi)/2
            if correction(p, j, mid) < 0:
                hi = mid
            else:
                lo = mid
        assert correction(p, j, hi) < 0
        assert correction(p, j-2, hi) > 0 and correction(p, j+2, hi) > 0
        print(p, j, j-1, j, hi)
    print("first odd columns", len(TRIGGERS), "cutoffs", 2*len(TRIGGERS))


def words(n):
    for i in range(1 << (n-1)):
        yield format((i << 1)+1, f"0{n}b")


def hits(word, pattern):
    return sum(word.startswith(pattern, i) for i in range(len(word)))


def choose(n, k):
    return comb(n, k) if n >= 0 and k >= 0 else 0


def refinements():
    checked = 0
    for n in range(2, 13):
        for k in range(n+1):
            a, b, refined = ([0]*(n+2) for _ in range(3))
            for word in words(n):
                g = hits(word, "011")
                if hits(word, "10")+g == k:
                    a[g] += 1
                    refined[g + (word[0] == "1")] += 1
            for word in words(n-1):
                g = hits(word, "011")
                if hits(word, "01")+g == k:
                    b[g] += 1
            for r, value in enumerate(refined):
                assert value == choose(k+2-r, r)*choose(n-k-2+r, k)
                assert value == a[r]-b[r]+(b[r-1] if r else 0)
                checked += 1
            if n == 4 and k <= 2:
                print("n=4 k", k, "model", a[:3], "Schubr", refined[:3])
    print("coefficient checks", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    refinements()
    long_columns()
