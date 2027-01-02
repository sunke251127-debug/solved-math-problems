"""Integer slope tests at the lower ends of the certified common windows."""
from fractions import Fraction as Q
from pathlib import Path

from axis_scale import odd_slope


def slopes(num, den, limit):
    # a_i=den^i C_i(num/den), b_i the same sum with a factor #monomers.
    a,c = 1,den
    b,d = 0,den
    u = num*den
    for j in range(1,limit):
        if j % 2:
            m = j+1
            yield m, Q(m*m*u**j*d, (m+1)*c**3)
        a,c,b,d = c,den*c+u*a,d,den*(c+d)+u*b


def main():
    table = {}
    for line in Path(__file__).with_name("window_contacts.txt").read_text(encoding="utf8").splitlines():
        p, _, _, _, bound = map(int, line.split())
        table[p] = bound
    limits = {}
    for p in range(55, 201):
        l = table[max(56,p)]
        den = 100000*p*p
        lower = dict(slopes(l,den,126))
        upper = dict(slopes(l+1,den,126))
        for m in (36,88,124):
            if p in (55,100,200):
                assert lower[m] == odd_slope(m,Q(l,den))
        for m in range(36,125,2):
            if lower[m] <= Q(13,50):
                break
            if m-1>p:
                assert upper[m] < Q(m*(p+1),m+1)
            limits[p] = m-1
        assert limits[p]>=87
    grouped = []
    for p,k in limits.items():
        if not grouped or k != grouped[-1][2]:
            grouped.append([p,p,k])
        else:
            grouped[-1][1]=p
    print("P_min P_max K_max")
    for group in grouped:
        print(*group)
    print("PASS 55..200, all 34..87, extra 88..123 pairs",
          sum(k-87 for k in limits.values()))
    print("PASS extra pairs with finite W",
          sum(k+(k%2==0)>p for p,h in limits.items() for k in range(88,h+1)))
    assert odd_slope(88,Q(104)) > Q(13,50)
    print("PASS S_88(104) > 0.26")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main()
