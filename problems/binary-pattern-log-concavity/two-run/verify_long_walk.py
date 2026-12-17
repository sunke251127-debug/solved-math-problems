"""Independent finite checks for RunProcess and RunFamily using rational laws."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial, prod


def law(step):
    current, after = defaultdict(F), defaultdict(F)
    for (x, d), a in step.items():
        current[x] += a
        after[x+d] += a
    return current, after


def transition(p, step, q):
    """Increment 0 is possible only at the boundary or after reflection."""
    new = defaultdict(F)
    _, after = law(step)
    for y, mass in after.items():
        for d in range(1, p+1):
            new[y, d] += (1-q)*mass/p
    for (x, d), a in step.items():
        new[x+d, p-d] += q*a
    return new


def walk(p, eps, z, depth):
    gen = {0: F(1)}
    nxt = {0: eps, **{i: F(1) for i in range(1, p+1)}}
    step = {(0, d): a/(p+eps) for d, a in nxt.items()}
    out, states = [], []
    for j in range(depth+1):
        cur, after = law(step)
        mass, future = sum(gen.values()), sum(nxt.values())
        assert sum(step.values()) == 1 and min(step.values()) >= 0
        assert all(0 <= d <= p and 0 <= x <= p*j for x, d in step)
        assert all(mass*cur[i] == gen.get(i, 0) for i in range(p*j+1))
        assert all(future*after[i] == nxt.get(i, 0) for i in range(p*(j+1)+1))
        u = sum(d*a for (x, d), a in step.items())
        t = sum(x*a for x, a in cur.items())
        assert sum((x-t)**2*a for x, a in cur.items()) <= F(3*j*p*p, 8)
        assert sum((d-u)**2*a for (x, d), a in step.items()) <= F(p*p, 4)
        if j:
            assert j*abs(u-states[-1][3]) <= F(1, 2)
        out.append((mass, gen))
        states.append((step, cur, t, u))
        # Independent unnormalized polynomial recurrence.
        new = defaultdict(F)
        for i, a in nxt.items():
            for d in range(1, p+1):
                new[i+d] += a
        for i, a in gen.items():
            new[i+p] += z*a
        q = z*mass/sum(new.values())
        assert 0 <= q <= F(1, 5)
        step = transition(p, step, q)
        gen, nxt = nxt, new
    return out, states


def yval(p, j, s, N, out, states):
    mass, gen = out[j]
    step, cur, t, u = states[j]
    val = sum(a*comb(N-x, s) for x, a in gen.items())
    y = val*factorial(s)/(mass*N**s)
    W = {x: F(prod(N-x-i for i in range(s)), N**s) for x in cur}
    assert y == sum(cur[x]*v for x, v in W.items())
    return y, t+(s+1)*u+s


def verify():
    cases = 0
    for p in (2, 3, 4, 7, 12):
        for eps in (F(0), F(3, 8), F(1)):
            for z in (F(0), F(1, 13), F(4, 5), F(1)):
                out, states = walk(p, eps, z, 12)
                for j in range(1, 12):
                    for s in (j-1, j, j+1):
                        if not s:
                            continue
                        for N in (2*p*s*(s+1), 2*p*s*(s+1)+1, 13*p*(s+1)**2):
                            a, u = yval(p, j-1, s-1, N, out, states)
                            b, v = yval(p, j, s, N, out, states)
                            c, _ = yval(p, j+1, s+1, N, out, states)
                            assert a >= F(1, 2) and b >= F(1, 2)
                            assert v-u >= p+1
                            assert b/a >= 1-u/N-F((s-1)*s*p*p, 8*N*N)
                            assert c/b <= 1-v/N+F(s*(s+1)*(15*p*p+8*p), 8*N*N)
                            assert a*c < b*b
                            beta = F(s*(s+1)*(2*p*p+p), N*N)
                            margin = (v-u)/N-beta
                            assert F(1, 2*N) <= margin <= 1-a*c/(b*b)
                            assert b/a <= 1
                            assert abs(b/a-c/b-(v-u)/N) <= beta
                            cases += 1
    out, states = walk(2, F(1), F(1), 3)
    t1, u1 = states[1][2:]
    t2, u2 = states[2][2:]
    factor = out[1][0]*out[3][0]/out[2][0]**2
    assert 2-factor == F(47, 49)
    assert factor*(t2+2*u2+1-(t1+u1)) == F(1311, 343)
    print(f"Exact coupled laws at 60 parameter triples, {cases:,} diagonal comparisons.")


if __name__ == "__main__":
    verify()
