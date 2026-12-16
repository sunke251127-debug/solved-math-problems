"""Certify the degree of the common critical weight, using integer arithmetic."""

from verify_row_profile import polynomial


# Ascending coefficients of the nontrivial discriminant factor.
P = [-253, -64508, 10354607, 36863208, -794920047, -13539692100,
     -115946509971, -563464799016, -1587388128960, -2603941196032,
     -2333426225648, -1119125238400, -691204925184, -3735060480, 15925248]


def determinant(m):
    """Fraction-free Bareiss elimination."""
    prev = sign = 1
    for i in range(len(m)-1):
        if not m[i][i]:
            j = next((j for j in range(i+1, len(m)) if m[j][i]), None)
            if j is None:
                return 0
            m[i], m[j] = m[j], m[i]
            sign *= -1
        row = m[i]
        for other in m[i+1:]:
            for j in range(i+1, len(m)):
                a = row[i]*other[j]-row[j]*other[i]
                assert a % prev == 0
                other[j] = a//prev
        prev = row[i]
    return sign*m[-1][-1]


def verify_identity():
    # The Sylvester determinant has degree at most 15*3 = 45 in z.
    for z in range(46):
        a = polynomial(z)
        b = [k*c for k, c in enumerate(a) if k]
        m = []
        for v, n in [(a, 7), (b, 8)]:
            for i in range(n):
                m.append([0]*i+v[::-1]+[0]*(n-1-i))
        w = sum(c*z**k for k, c in enumerate(P))
        assert determinant(m) == 6*8192*z**4*(z-1)**2*(3*z+1)*(4*z+1)**10*w


p = 101


def trim(a):
    while a and a[-1] % p == 0:
        a.pop()
    return a


def rem(a, b):
    c = a.copy()
    inv = pow(b[-1], -1, p)
    while len(trim(c)) >= len(b):
        k = len(c)-len(b)
        q = c[-1]*inv % p
        for i, v in enumerate(b):
            c[k+i] = (c[k+i]-q*v) % p
    return c


def times(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return rem(c, P)


def irreducible():
    # No irreducible factor of degree at most 7. A reducible
    # polynomial of degree 14 would have one.
    assert len(P) == 15 and P[-1] % p
    x = [0, 1]
    for _ in range(7):
        y = [1]
        for _ in range(p):
            y = times(y, x)
        x = y
        a, b = P, x.copy()+[0, 0]
        b[1] -= 1
        trim(b)
        while b:
            a, b = b, rem(a, b)
        assert len(a) == 1


if __name__ == "__main__":
    verify_identity()
    irreducible()
    print("Degree 14 confirmed by 46 Sylvester determinants and seven tests modulo 101.")
