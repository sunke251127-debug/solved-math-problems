"""Unbounded mode, score 16..33. Reuse the exact Newton tests of two_search_low."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from math import comb
from pathlib import Path

import two_search as S
from finite import CASES, row
from two_search_low import entire, target, first_odd


def location(task):
    """The odd target is constrained by j <= p for the low-score comparisons."""
    p, k, idx = task
    e, dr, ds = CASES[idx]
    r, s = k+dr, k+ds
    cutoff, odd = target(p,k)
    assert odd <= p < first_odd(k) and cutoff == odd
    F, H = S.odd_factors(p,k,odd)
    T = p*(r+1)
    lo = r+s-e
    assert T >= lo
    tail = []
    for N in range(lo, T+2*s+1):
        a,b,c = (S.Poly(row(r+i,s+i,N,p,e)) for i in (-1,0,1))
        assert b
        outer = a*c
        core = b*b
        if N < T:
            assert entire(F*core-H*outer, True) or entire(
                ((k+1)*(cutoff+2)-cutoff-1)*core-(k+1)*(cutoff+2)*outer, True
            ), (p,k,idx,N)
        else:
            tail.append(F*core-H*outer)
    assert all(entire(f,i==0) for i,f in enumerate(S.diffs(tail))), (p,k,idx,'tail')
    return T-lo, len(tail)


def piece(task):
    k,idx,M = task
    e,dr,ds = CASES[idx]
    r,s = k+dr,k+ds
    p0 = first_odd(k)
    assert p0 >= 17 and 1 <= M <= r+1
    degree = 2*(r+s)
    F,H = (k+1,k+2) if M > r and r%2 == 0 else S.odd_factors(1,k,p0)
    times = [
        S.Poly([1,a])**d for a,d in ((2,8),(1,32),(4,32),(1,128),(4,128))
    ]
    counts = [0]*(len(times)+1)
    support = 0

    def at(t,p):
        nonlocal support
        N = M*p+t
        x = S.Poly([0,p*p])
        a,b,c = (S.Poly(row(r+i,s+i,N,p,e))(x) for i in (-1,0,1))
        g = F*(b*b)-H*(a*c)
        assert bool(b)==(N>=r+s-e) and (not b or g)
        support += int(bool(b))
        return g

    def inspect(values, coord):
        for i,g in enumerate(S.diffs(values)):
            if not g or min(g) >= 0:
                counts[0] += 1
                continue
            for d,mul in enumerate(times,1):
                if min(g*mul) >= 0:
                    counts[d] += 1
                    break
            else:
                raise ArithmeticError((k,idx,M,coord,i))

    if M <= r:
        for t in range(p0):
            inspect([at(t,p0+v) for v in range(degree+1)],-1-t)
    grid = []
    for u in range(degree+1):
        t = p0+u if M <= r else u
        base = t+1 if M <= r else p0
        grid.append(list(S.diffs([at(t,base+v) for v in range(degree+1-u)])))
    for v in range(degree+1):
        inspect([line[v] for line in grid[:degree+1-v]], v)
    assert sum(counts) == comb(degree+2,2)+(p0*(degree+1) if M<=r else 0)
    return 1+(p0 if M<=r else 0), support, *counts


def summed(pool, f, tasks):
    return list(map(sum, zip(*pool.map(f,tasks))))


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--flint-dir",type=Path)
    arg.add_argument("--jobs",type=int,default=1)
    args = arg.parse_args()
    base = str(args.flint_dir.resolve()) if args.flint_dir else None
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=S.init, initargs=(base,)) as pool:
        print("k points tail pieces supported direct A B C D E", flush=True)
        total = []
        for k in range(33,15,-1):
            small = summed(pool,location,[(p,k,i) for p in range(15,first_odd(k)) for i in range(4)])
            large = summed(pool,piece,[(k,i,M) for i in range(4) for M in range(k+CASES[i][1]+1,0,-1)])
            print(k,*small,*large,flush=True)
            total.append(small+large)
        print("PASS 16..33, j(K)<=P, p>=15",*map(sum,zip(*total)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main()
