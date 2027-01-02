"""方向 I 的局部整数证书。见 07-audit.md，仅用 Python 标准库。"""
from math import comb

P = 381289
D = 10**14
# k 从 116 到 123。给出预选串长和返回根下端乘 D，均须通过整数检查。
CASES = (
    (8822756, 20077189711054362),
    (8898699, 20071310273921956),
    (8954239, 20830322909282254),
    (9030007, 20824651776839544),
    (9085653, 21591912454739745),
    (9161250, 21586430655575390),
    (9216985, 22362166976448766),
    (9292418, 22356858230228083),
)


def capped(t, d, q, p):
    """对 binom(t,d) 迭代 q 次 f(t) -> f(t)-f(t-p)，负上标视为零。"""
    v = [comb(t - h*p, d) if h*p <= t else 0 for h in range(q+1)]
    for i in range(q, 0, -1):
        v = [v[h] - v[h+1] for h in range(i)]
    assert v[0] >= 0
    return v[0]


def row(n, s, p):
    """由开头 1 的游程长度是零还是正分别计算，变量为 lambda。"""
    result = []
    for g in range(min((s+1)//2, (n-1)//p)+1):
        h = s+1-g
        q = h-g
        t = n-1-g*p
        value = comb(h, g)*capped(t, 2*h-1, q, p)
        if q:
            value += comb(h-1, g)*capped(t, 2*h-2, q-1, p)
        result.append(value*p**(2*g))
    return result


def literal():
    checked = 0
    for n in range(1, 11):
        for p in range(1, 5):
            expected = {}
            for s in range(n+1):
                for g, value in enumerate(row(n, s, p)):
                    if value:
                        expected[s, g] = value
            for a in range(1, p+2):
                pattern = "0"*a + "1"*(p+2-a)
                counted = {}
                for bits in range(1 << (n-1)):
                    word = format((bits << 1) + 1, f"0{n}b")
                    g = sum(word.startswith(pattern, i) for i in range(n))
                    s = sum(word.startswith("10", i) for i in range(n)) + g
                    counted[s, g] = counted.get((s, g), 0) + p**(2*g)
                    checked += 1
                assert counted == expected
    print("literal checks", checked)


def times(a, b):
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return v


def minus(a, b, multiplier=1):
    v = a[:] + [0]*max(0, len(b)-len(a))
    for i, x in enumerate(b):
        v[i] -= multiplier*x
    return v


def shift(a, u):
    """升幂系数，x 代为 x+u。"""
    v = a[:]
    for i in range(1, len(v)):
        for j in range(len(v)-2, i-2, -1):
            v[j] += v[j+1]*u
    return v


def value(a, x, d):
    """d^deg f(x/d)，允许按已知次数补零。"""
    y, scale = 0, 1
    for c in reversed(a):
        y = y*x + c*scale
        scale *= d
    return y


def sign_blocks(a):
    assert all(a)
    return tuple(i for i, x in enumerate(a) if i and (x > 0) != (a[i-1] > 0))


def isolate(evaluate, a, b):
    """传入整数端点，返回隔离区间左端乘 D。遇有格点根则报错。"""
    left, right = a*D, b*D
    orientation = 1 if evaluate(left) < 0 else -1
    assert evaluate(left)*orientation < 0 < evaluate(right)*orientation
    while right-left > 1:
        x = (left+right)//2
        w = evaluate(x)*orientation
        assert w
        if w > 0:
            right = x
        else:
            left = x
    return left


def crossing(k, n, offset, lo):
    j = k + (k % 2 == 0)
    A, B, H = (row(n, s, P) for s in range(k-1, k+2))
    assert len(A) == len(B) == len(H) and all(x > 0 for x in A+B+H)
    C = [comb(j-i, i) for i in range((j+1)//2)]
    AA, BB, CC = times(A, H), times(B, B), times(C, C)
    # 固定列参照 O_j 在 lambda >= 75 上严格小于 Q_k。
    assert (k+2)*(j+1)**2*75**j > (j-k)*value(C, 75, 1)**2
    c = (k+1)*(j+2)
    left = [c*x for x in times(minus(BB, AA), CC)]
    F = minus(left, times(BB, minus(CC, [0]*j+[j+1])), j+1)
    assert len(F)-1 == 2*(len(B)-1)+j
    assert F[0] > 0 and sign_blocks(F) == (j+4, j+(11 if k == 116 else 12))
    shifted = shift(F, 200)
    cut = (1, 6, 10, 15)[(k-116)//2]
    assert shifted[0] < 0 and sign_blocks(shifted) == (cut,)
    near = shift(F, lo//D)
    assert near[0] < 0 and sign_blocks(near) == (1,)

    def test(x):
        a, b, h, w = (value(t, x, D) for t in (A, B, H, C))
        return c*D*w*w*(b*b-a*h)-(j+1)*b*b*(D*w*w-(j+1)*x**j)

    entry = isolate(test, 75, 77)
    back = isolate(test, lo//D, lo//D+1)
    for x in (entry, entry+1, back, back+1, lo, lo+1):
        v = test(x)
        assert value(F, x, D) == value(shifted, x-200*D, D) == v
        assert (v < 0) == (entry < x <= back) and v
    if offset == 0:
        assert back == lo
    else:
        assert back < lo
    print("row", k, n, len(B)-1, len(F)-1, *sign_blocks(F), cut,
          entry, back, "-+" if not offset else "++")
    return AA, BB, entry, back


def tie(center, neighbor, offset, k):
    """G_neighbor-G_center 的分子忽略正因子。"""
    a, b = center[:2]
    x, y = neighbor[:2]
    S = minus(times(a, y), times(x, b))
    degree = len(S)-1
    # T(t)=(1+t)^degree S((75+400t)/(1+t))
    w = [c*325**i for i, c in enumerate(shift(S, 75))]
    T = [sum(w[i]*comb(degree-i, h-i) for i in range(h+1))
         for h in range(degree+1)]
    assert T[0]*offset < 0 and T[-1]*offset > 0
    cut = (46, 46, 48, 48, 50, 52, 54, 54)[k-116]
    assert sign_blocks(T) == (cut,)
    assert value(T, 1, 1) == value(S, 475, 2)
    point = isolate(lambda q: value(S, q, D), 75, 400)
    assert value(S, point, D)*offset < 0 < value(S, point+1, D)*offset
    return point


def main():
    if not __debug__:
        raise RuntimeError("请开启断言")
    literal()
    print("P", P, "D", D)
    print("row k n degB degF neg_from pos_again shift200_pos_from entry back signs")
    print("tie k n longer_to_center center_to_shorter")
    for k, (n, lo) in enumerate(CASES, 116):
        short, center, long = (crossing(k, n+e, e, lo) for e in (-1, 0, 1))
        assert long[2] < center[2] < short[2]
        early = tie(center, long, 1, k)
        late = tie(center, short, -1, k)
        assert 200*D < early < lo < late < 224*D
        print("tie", k, n, early, late)
    print("OK: 24 rows, 48 reference crossings, 16 adjacent-length ties")


if __name__ == "__main__":
    main()
