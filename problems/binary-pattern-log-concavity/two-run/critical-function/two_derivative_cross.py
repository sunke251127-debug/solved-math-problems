"""07-derivative-middle.md 的补充交叉检查。主证明不依赖 python-flint。"""
import sys

if len(sys.argv) == 2:
    sys.path.insert(0, sys.argv[1])
from flint import arb as R, ctx

ctx.threads = 1
ctx.prec = 112


def derivatives(a, e):
    # 直接使用 b、c 的定义。F_j 和 z_j 是两次复合前各阶导数的模上界。
    phi = a.sinh()/a
    b = a/a.tanh()-1
    c = 1-(1/phi)**2
    if b*e > 1 or e**2*(phi**2+800) > phi**2:
        return False
    if not (b > 0 and c > 0):
        return None
    d = e/(1-e**2).sqrt()
    B = d/(1-d**2).sqrt()
    M = 1+a-b*e
    V = 1+c*e+b**2*e*(1-e**2)
    if not (M > 0 and V > 0):
        return None
    h = ((R(1)/124).min(20*d/phi)).upper().sqrt()
    z2 = c+b**2
    z1 = z2.sqrt()
    z3, z4 = z2*a, z2*a**2
    f1, f2 = B, B**3
    f3, f4 = B**3+3*B**5, 9*B**5+15*B**7
    q = 1+a+f1*z1
    p = 1+f1*z2+f2*z1**2
    u = 2+f1*z3+3*f2*z1*z2+f3*z1**3
    v = 6+f1*z4+f2*(4*z1*z3+3*z2**2)+6*f3*z2*z1**2+f4*z1**4
    rho = h/V.sqrt()
    values = ((2+(1+B)*f1*z1)*rho, u*rho/(6*V), u*rho**2/(6*M),
              v*rho**2/(24*V), p*rho/M, M*rho, (1+p)*rho**2/2,
              q/M, V/M**2, (a*h)**2, z2*h**2, V*(a*h)**2)
    return values


def parameters():
    caps = tuple(map(R, (".2", ".055", ".0023", ".0055", ".06", ".58",
                         ".01", "1.6", ".25", ".64", ".50", "6.2")))
    upper = [R(0)]*len(caps)
    seen = [0, 0, 0]

    def split(la, ua, le, ue, depth=0):
        assert depth < 50
        val = derivatives(la.union(ua), le.union(ue))
        if val is False:
            seen[0] += 1
        elif val is not None and all(v < w for v, w in zip(val, caps)):
            seen[1] += 1
            for j, v in enumerate(val):
                upper[j] = upper[j].max(v.upper())
        elif depth % 2:
            m = (le+ue)/2
            split(la, ua, le, m, depth+1)
            split(la, ua, m, ue, depth+1)
        else:
            m = (la+ua)/2
            split(la, m, le, ue, depth+1)
            split(m, ua, le, ue, depth+1)
        seen[2] = max(seen[2], depth)

    split(R("1.8"), R(12), R(0), R(".31"))
    print("Arb adaptive: discarded, certified, depth", *seen)
    print("Arb upper bounds x10^6", *(int((x*10**6).ceil().unique_fmpz()) for x in upper))


def main_arc():
    # 区间总宽度 7/4096，直接取 exp 和 cos 的区间像。
    n = 4096
    center, center_hi, deficit = R(0), R(0), R(0)
    for i in range(n):
        x = R(7*i).union(7*i+7)/n
        lo = (-R(".51")*x**2-R(".0055")*x**4).exp()
        hi = R("1.12")*(-R(".495")*x**2+R(".0055")*x**4).exp()
        w = R(".2")*x+R(".055")*x**3
        lower_cos = w.min(R.pi()).cos().lower()
        d = 1+R(".0023")*x**2
        amplitude = lo if lower_cos >= 0 else hi
        center += amplitude*lower_cos
        center_hi += hi
        weight = (2-d)**2*(1-(R(".58")*x*d)**2/12).max(0)
        main = x**2/2*lower_cos*amplitude*(weight if lower_cos >= 0 else d**2)
        err = R(".06")**2*x**4/8+R(".03")*x**3*d*w.min(1)
        deficit += main-hi*err
    # 用 x^2<=x^3/B、w^2<=w^3/B 直接放大两尾。
    def tail(b, n):
        z = 1+b*b/124
        y = 124**2/2*(z**(-59)/59-z**(-60)/60)
        if n == 2:
            return y/b
        return 124**3/2*(z**(-58)/58-2*z**(-59)/59+z**(-60)/60)

    m = R(".17")
    total = ((1+49*m)*(-49*m).exp()/(14*m**2)+tail(R("3.9"), 2)
             +tail(R("5.85"), 5)/R("1.8")**3)
    total *= R("1.12")
    left = center*7/n-total/49
    right = center_hi*7/n+total/49
    gap = deficit*7/n-total*R("1.6")**2/2
    assert left > R("1.12") and right < R("1.45") and gap > R(".26")
    print("Arb principal including tails", left.lower().str(8), right.upper().str(8),
          gap.lower().str(8))

def second_arc():
    # 让切点随 a 的左端变化。直接把 x=1/r 放在闭区间 [0,1/124]。
    factor = R("1.12")
    v0 = 2*(R(126)/124)/(1-R(".31")**2).sqrt()
    assert factor*R(2).sqrt()*(R(124)*R.pi()/240).sqrt() < R(".72").exp()
    counts = [0, 0, 0]

    def split(left, right, xl, xu, n=0):
        assert n < 44
        phi = left.sinh()/left
        bmin, bmax = left/left.tanh()-1, right/right.tanh()-1
        f0 = v0/phi+R(".36")
        c = f0-1
        # f=1+min(c,1.12c) 至少 f0。用 Arb 直接取反余弦。
        alpha = c.max(c/factor).acos()
        L = (right-1)**2+1
        v = R("1.31")+bmax
        D = alpha**2/(124*L)
        xtop = xu
        if bmin > 1:
            xtop = xu.min(20/(phi*(bmin**2-1).sqrt()))
            if xtop < xl:
                counts[0] += 1
                return
        coeff = factor*(v*L).sqrt()*124/(120*alpha)
        frac = xtop/(xtop+D)
        if coeff*xtop.sqrt()/(xl+D)*frac**59 < R(".10"):
            counts[1] += 1
            return
        if bmin > 1 and xl > 0:
            e0 = (-2*(1/xl+2)/(phi*(bmin**2-1).sqrt())).exp()
            if coeff*xtop.sqrt()*frac**60 < R(".10")*e0:
                counts[2] += 1
                return
        if n%2:
            mid = (xl+xu)/2
            split(left, right, xl, mid, n+1)
            split(left, right, mid, xu, n+1)
        else:
            mid = (left+right)/2
            split(left, mid, xl, xu, n+1)
            split(mid, right, xl, xu, n+1)

    split(R("1.8"), R(12), R(0), R(1)/124)
    print("Arb secondary: discarded, <.1/r, <.1E", *counts)


def small_y():
    # 与有理核验不同，直接算整个 a 区间的像，再按需二分。
    def check(lo, hi):
        a = lo.union(hi)
        b = a/a.tanh()-1
        J = 1-R("1.03")/248*(R("2.26")*(1+2*b**2)+(1+R("1.02")*b)**2)
        target = R("1.012")/R(2).tanh()*(R("2.036")*a/a.sinh()).tanh()
        if J > target+R(".03"):
            return 1
        assert hi-lo > R(".00001")
        mid = (lo+hi)/2
        return check(lo, mid)+check(mid, hi)

    print("Arb y<=2: interval count", check(R("1.8"), R("6.3")))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    small_y()
    parameters()
    main_arc()
    second_arc()
