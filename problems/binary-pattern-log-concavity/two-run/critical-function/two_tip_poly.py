"""Integer tests within a fixed distance of the lower support (15-edge.md)."""
from argparse import ArgumentParser
from functools import cache
from math import comb, factorial
from pathlib import Path

import two_search as S
from finite import CASES


@cache
def falling(a,b,d):
    if d==0:
        return S.Poly([1])
    return falling(a,b,d-1)*(a*k+b-d+1)


def row(p,rho,delta,ep,N,j,F):
    # n = 2k + rho + delta + N. The integer F clears all factorials.
    out = []
    for g in range((N-2*j)//(p-2)+1):
        G = S.Poly()
        for c in range(ep+1):
            l = N-2*j-ep+c-(p-2)*g
            H = S.Poly()
            for a in range(l//p+1):
                L = l-p*a
                fac = factorial(g)*factorial(a)*factorial(L)
                assert F%fac==0
                H += (falling(1,rho+j-c-2*g,a)
                      *falling(2,rho+delta+2*j-c-2*g+L,L)*((-1)**a*(F//fac)))
            G += H*falling(1,rho+j-c-g,g)
        out.append(G)
    return out


def check(p,ep,rho,delta,N):
    F = factorial(N+2)
    A,B,C = [row(p,rho,delta,ep,N,j,F) for j in (-1,0,1)]
    D = [S.Poly() for i in range(2*N//(p-2)+1)]
    for i,u in enumerate(B):
        for j,v in enumerate(B):
            D[i+j] += k*u*v
    for i,u in enumerate(A):
        for j,v in enumerate(C):
            D[i+j] -= (k+1)*u*v
    if all(not u or min(u)>=0 for u in D):
        assert D[0][0]>0
        return 0
    L = len(D)-1
    v = [u*(203*k)**i*200**(L-i) for i,u in enumerate(D)]
    for i in range(L+1):
        w = sum((v[j]*comb(L-j,i-j) for j in range(i+1)),S.Poly())
        assert w and w[0]>0 and min(w)>=0,(p,ep,rho,delta,N,i)
    return 1


def main():
    global k
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--flint-dir",type=Path)
    args = arg.parse_args()
    S.init(str(args.flint_dir.resolve()) if args.flint_dir else None)
    k = S.Poly([352,1])
    total = 0
    for p in range(4,10):
        limit = 60 if p==4 else 14 if p==5 else 12
        counts = [0,0]
        for ep,rho,delta in CASES:
            for n in range(2,limit+1):
                counts[check(p,ep,rho,delta,n)] += 1
        assert sum(counts) == 4*(limit-1)
        total += sum(counts)
        print("PASS",p,"direct",counts[0],"ratio",counts[1],flush=True)
    print("PASS lower support 4..9, cases",total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main()
