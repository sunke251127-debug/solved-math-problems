"""Small positive saddle, explicit uniform expansion.

The coefficient jets are in w where the complex argument is y*exp(w).
See ../triple-cutoffs.md.
"""

from math import factorial, prod
from rigorous import Interval, S, ONE, ZERO
from edges import LIMIT, require


N = 60
SMALL = Interval(0, (ONE/LIMIT).b)


def convolution(a, b, n):
    return [sum((a[i]*b[j-i] for i in range(j+1)), ZERO) for j in range(n)]


def divide(a, b, n):
    out = []
    inv = 1/b[0]
    for i in range(n):
        out.append((a[i]-sum((out[j]*b[i-j] for j in range(i)), ZERO))*inv)
    return out


def sqrt_jet(a):
    out = [a[0].sqrt()]
    inv = 1/(2*out[0])
    for i in range(1, len(a)):
        out.append((a[i]-sum((out[j]*out[i-j] for j in range(1, i)), ZERO))*inv)
    return out


def get_jets(y, n):
    P, Q, u, w, invw = [], [], [], [], []
    for i in range(n):
        den = factorial(i)
        t = ONE/den
        a = y/den
        b = (y**2*2**i)/den
        u.append(a)
        w.append(t)
        invw.append((-1)**i*t)
        Q.append(int(i == 0)+a+b)
        P.append(int(i == 0)+6*a+3*b+(2*y**3*3**i+y**4*4**i)/den)
    W = sqrt_jet(P)
    M = [(q+r)/2 for q, r in zip(Q, W)]
    A = convolution(w, M, n)
    lam = [int(i == 0)+y*x for i, x in enumerate(A)]
    f = divide([i*A[i] for i in range(n)], lam, n)  # D log(lambda) / y
    f = [ZERO]+[f[i]/i for i in range(1, n)]
    # In model IV the common factor y cancels in the amplitude ratio.
    S2 = divide(M, W, n)
    LW = divide(lam, W, n)
    S3 = convolution(LW, invw, n)
    S1 = [a+b for a, b in zip(S2, LW)]
    tail = divide([a+b for a, b in zip(S2, convolution(u, S2, n))], lam, n)
    S0 = [a+b+c for a, b, c in zip(S2, tail, divide(u, W, n))]
    return f, [S0, S1, S2, S3]


def exp_jet(a):
    out = [ONE]
    for i in range(1, len(a)):
        out.append(sum((j*a[j]*out[i-j] for j in range(1, i+1)), ZERO)/i)
    return out


def power_series(f, m, n):
    """Coefficients of (1+2*Z)^(-m/2), Z[0]=0."""
    out = [ONE]
    for i in range(1, n):
        out.append(sum((((2-m)*j-2*i)*f[j]*out[i-j]
                        for j in range(1, i+1)), ZERO)/i)
    return out


def coefficient(a, b, n):
    return sum((a[j]*b[n-j] for j in range(n+1)), ZERO)


def integrals(y, n=N):
    f, raw = get_jets(y, n+2)
    return integrate_jets(y, f, raw, n)


def integrate_jets(y, f, raw, n):
    hp, vp = f[1], 2*f[2]
    h, v = y*hp, y*vp
    s = 1+h
    Z = [ZERO]+[u/vp for u in f[3:]]
    logbound = sum((z.absolute() for z in Z), ZERO) if n == N else None
    X = [ZERO, s]+[y*a for a in f[2:]]
    plus, minus = exp_jet(X), exp_jet([-x for x in X])
    u = [(a+b)/(s*s) for a, b in zip(plus[2:], minus[2:])]
    vfun = [(a-b)/(2*s) for a, b in zip(plus[1:], minus[1:])]
    u[0], vfun[0] = ONE, ONE
    a = [[ONE]+[x/b[0] for x in b[1:n]] for b in raw]
    b = [convolution(amp, u, n) for amp in a]
    c = [convolution(amp, vfun, n) for amp in a]
    table = [[[], [], []] for _ in range(4)]
    eta = hp/vp
    for i in range(n//2):
        r = 2*i
        m = (-1)**i*prod(range(1, r+1, 2))*eta**i
        phi = power_series(Z, r+1, r+1)
        psi = power_series(Z, r+3, r+2)
        for j, (A, B, C) in enumerate(table):
            A.append(coefficient(a[j], phi, r)*m)
            B.append(coefficient(b[j], psi, r)*(r+1)*m)
            C.append(-coefficient(c[j], psi, r+1)*(r+1)*m)
    return h, v, hp, vp, logbound, table


def horner(a, t=SMALL):
    r = ZERO
    for x in reversed(a):
        r = x+t*r
    return r


def gap_series(I, U, V, extra, gamma, eta, s):
    degree = 8

    def full(a, b):
        return [sum((a[i]*b[j-i] for i in range(max(0, j-len(b)+1), min(j+1, len(a)))),
                    ZERO) for j in range(len(a)+len(b)-1)]
    denom = full(I, I)
    numer = full(U, I)+[ZERO]
    for i, (vv, uu) in enumerate(zip(full(V, V), full(U, U)), 1):
        numer[i] += eta*(vv-s*s*uu/4)
    numer.append(ZERO)
    for j in range(len(numer)-1, 0, -1):
        numer[j] += (1+extra)*numer[j-1]
    # Divide through 'degree'. Enclose the remainder divided by
    # t^(degree+1) on the entire interval 0 <= t <= 1/256.
    coeffs = []
    require(denom[0].a == denom[0].b == S, denom[0])
    numer.extend([ZERO]*(degree-2))
    for j in range(degree+1):
        curr = numer[j]
        for i, x in enumerate(denom):
            numer[i+j] -= curr*x
        coeffs.append(curr*gamma)
    low = horner(denom)
    require(low.a > 0, low)
    coeffs.append(gamma*horner(numer[degree+1:])/low)
    return coeffs


class Second:
    """Enclose a value and its first two Euler derivatives."""

    __slots__ = "val", "der", "sec"

    def __init__(self, a, d=ZERO, e=ZERO):
        self.val, self.der, self.sec = a, d, e

    def __neg__(self):
        return Second(-self.val, -self.der, -self.sec)

    def __add__(self, z):
        if type(z) is Second:
            return Second(self.val+z.val, self.der+z.der, self.sec+z.sec)
        return Second(self.val+z, self.der, self.sec)

    __radd__ = __add__

    def __sub__(self, z):
        return self+(-z)

    def __rsub__(self, z):
        return -self+z

    def __mul__(self, z):
        if type(z) is Second:
            return Second(self.val*z.val, self.der*z.val+self.val*z.der,
                          self.sec*z.val+2*self.der*z.der+self.val*z.sec)
        return Second(self.val*z, self.der*z, self.sec*z)

    __rmul__ = __mul__

    def inv(self):
        v = 1/self.val
        return Second(v, -self.der*v**2, 2*v**3*self.der**2-self.sec*v**2)

    def __truediv__(self, z):
        if type(z) is Second:
            return self*z.inv()
        return Second(self.val/z, self.der/z, self.sec/z)

    def __rtruediv__(self, z):
        return self.inv()*z

    def __pow__(self, n):
        require(n >= 0, n)
        if n == 0:
            return Second(ONE)
        if n == 1:
            return self
        return self*self**(n-1)


def proxy_coefficients(y):
    def lift(a, offset):
        return [Second(a[i], (i+1)*a[i+1]+offset*a[i],
                       (i+1)*(i+2)*a[i+2]+2*offset*(i+1)*a[i+1]+offset**2*a[i])
                for i in range(len(a)-2)]
    f, raw = get_jets(y, 22)
    raw = [lift(row, int(j == 3)) for j, row in enumerate(raw)]
    f = lift(f, -1)
    h, v, hp, vp, _, rows = integrate_jets(Second(y, y, y), f, raw, 18)
    eta = hp/vp
    s = 1+h
    gamma = eta*s**2
    table = []
    for j, (I, U, V) in enumerate(rows):
        den = convolution(I, I, 9)
        num = convolution(U, I, 9)
        usq = convolution(U, U, 8)
        vsq = convolution(V, V, 8)
        for i in range(1, 9):
            num[i] += eta*(vsq[i-1]-s**2*usq[i-1]/4)
        for i in range(8, 0, -1):
            num[i] += (1+int(j == 3))*num[i-1]
        den[0] = Second(ONE)
        num[0] = Second(ONE)
        vals = divide(num, den, 9)
        table.append([gamma*z for z in vals])
    return h.val, table




def exponential(t):
    term = total = ONE
    for j in range(1, 111):
        term = term*t/j
        total += term
    return total.lower()


def constants():
    # N=60 terms, |w|<=1, central arc |theta|<=23/25, |Z|<=7/25.
    t = LIMIT
    root = (ONE*t).sqrt()
    r = 11*ONE/25
    moment = prod(range(1, N+1, 2))/r**(N//2)/r.sqrt()
    power = (N+13)*32*(1+(N+1)/(4*r))*moment*t**3*root
    for _ in range(N):
        power /= root
    span = 23*root/25
    tail = N*32*3*span*t**3*root/exponential(r*span**2/2)
    outside = 120*t**4*root/exponential(t*ONE/5)
    require((power+tail+outside).b*10**6 < S, power, tail, outside)

    # v >= h for 0<y<=0.085. Factor y^2 out of the numerator and
    # majorize its negative terms at y=0.1.
    from radical import NUMS, P, Pair, L
    diff = NUMS[2]-2*Pair(P)*L*NUMS[1]
    for f in (diff.a, diff.b):
        require(min(f) == 2 and f[2] > 0, f)
        require(sum(a*10**(max(f)-i) for i, a in f.items() if a < 0 or i == 2) > 0, f)


def tail_loss(y, vp):
    q = 1/(1+y)
    p = y*q
    u = 1-p*q
    G = 1-2*p*q
    w = (u**2+4*p*q**3).sqrt()
    lam = q**3+p*(u+w)/2
    loss = 39*ONE/100
    b = u-q*G*loss
    rho = (1+b/(b*b+4*p*q**3).sqrt())/2
    v0 = vp*(1+y)**2
    outer = rho*G*loss/(lam*v0)
    inner = ((u+w)/2-5*p*q**3/2)/(lam*v0)
    require(b.a > 0 and min(outer.a, inner.a)*5 >= S, y, loss, outer, inner)


def box(a, b):
    return Interval(a*S//10**6, -(-b*S//10**6))


def test_box(a, b):
    y = box(a, b)
    h, v, hp, vp, logbound, rows = integrals(y)
    tail_loss(y, vp)
    require(vp.a*2 >= S and h.b*100 <= 15*S and v.b*5 <= S, y, h, v, hp, vp)
    # j >= N+2, coefficient of w^j in log(lambda) bounded by 40y/(3/2)^j.
    omitted = 120/vp*(2*ONE/3)**(N+2)
    require(25*(logbound+omitted).b < 7*S, y, logbound, omitted)
    eta = hp/vp
    gamma = eta*(1+h)**2
    require(gamma.b*10 < 12*S, gamma)
    local = a >= 13900 and b <= 21100
    if local:
        require(h.b*1000 < 23*S and 10*vp.b < 13*hp.a, y, h, vp, hp)
        _, jet = proxy_coefficients(y)
    for j, (I, U, V) in enumerate(rows):
        require(horner(I).a*10 > 9*S and horner(U).absolute().b*10 < 11*S
                and horner(V).absolute().b < 2*S, y, j)
        coeffs = gap_series(I, U, V, int(j == 3), gamma, eta, 1+h)
        # The numerical polynomials have known remainder after degree 8.
        if local:
            require(coeffs[-1].absolute().b*10**6 < S*LIMIT**6, y, j, coeffs[-1])
            proxy = horner(jet[j])
            second = (proxy.sec-proxy.der)/(y*y)
            dt = horner([i*x.val for i, x in enumerate(jet[j])][1:])
            require(second.a > 25*S and second.b < 100*S and dt.b*1000 < -S,
                    y, j, second, dt)
            if a == 14000:
                require(proxy.der.b < 0, y, j, proxy.der)
            if b == 21000:
                require(proxy.der.a > 0, y, j, proxy.der)
        # 10^(-10) exceeds the error from replacing the three integrals.
        if b <= 14000 or a >= 21000:
            require(horner(coeffs).a*10**10 > 9919000001*S, y, j, "lower", coeffs)
        if a == 17498 and b == 17502:
            require(horner(coeffs).b*10**10 < 9918999999*S, y, j, "upper", coeffs)


def verify():
    constants()
    test_box(17498, 17502)
    boxes = [(0, 9000, 100), (9000, 12000, 40), (12000, 13900, 10),
             (13900, 14000, 5), (14000, 21000, 20), (21000, 21100, 5),
             (21100, 24000, 10), (24000, 32000, 40), (32000, 85000, 250)]
    count = 1
    end = 0
    for a, b, step in boxes:
        require(a == end, a, end)
        for i in range(a, b, step):
            test_box(i, min(i+step, b))
            count += 1
        end = b
        print(f"Uniform expansion through y={end}/1000000.", flush=True)
    require(end == 85000, end)
    print(f"Refined estimates: {count:,} boxes including the two-length criterion.")


if __name__ == "__main__":
    verify()
