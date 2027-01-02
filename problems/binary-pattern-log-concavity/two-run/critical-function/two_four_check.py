"""Independent literal-pattern checks for (2)--(7) in 25-edge.md. Finite tests only."""
from fractions import Fraction as F
from functools import cache
from math import comb


def literal(basic, extra, k, z, lengths):
    # Extend the binary word directly. The state is the longest suffix that
    # is a proper prefix of one of the two patterns. Record only final ones.
    pre=sorted({v[:i] for v in (basic,extra) for i in range(len(v))})
    moves=[]
    for h,u in enumerate(pre):
        for bit in "01":
            v=u+bit
            j=pre.index(max((s for s in pre if v.endswith(s)),key=len))
            hit=int(v.endswith(extra))
            moves.append((h,j,hit+int(v.endswith(basic)),z if hit else 1,bit=="1"))
    states=[[0]*(k+2) for _ in pre]
    states[pre.index("")][0]=1
    answer={}
    for n in range(1,max(lengths)+1):
        new=[[0]*(k+2) for _ in pre]
        last=[0,0,0] if n in lengths else None
        for h,j,count,power,one in moves:
            a,b=states[h],new[j]
            for i in range(k+2-count):
                b[i+count]+=a[i]*power
            if one and last is not None:
                for i in range(3):
                    last[i]+=a[k-1+i-count]*power
        states=new
        if last is not None:
            answer[n]=last
    return answer


@cache
def coefficient(s,q,L):
    # [X^L](1-X)^(-s-1) S(X)^q by inclusion-exclusion.
    return sum((-1)**j*comb(q,j)*comb(s+q+L-4*j,L-4*j) for j in range(L//4+1))


def rows(k,z,ep,r,s,ell):
    m=ell//2
    p=r-2*m
    assert p>=6
    F0=F(m*(r-m)**2,p**3)
    out=[0,0,0]
    for c in range(ep+1):
        old=None
        for u in range(m+2):
            M=m-u
            L=ell-2*m-ep+c+2*u
            if L<0:
                continue
            q=p+2*u-c
            n=M+q
            D=[coefficient(s+i,q+3*i,L) for i in (-1,0,1)]
            a,b,h=[d*z**(M-i)*comb(n+2*i,M-i) if M>=i else 0
                   for i,d in zip((-1,0,1),D)]
            out=[i+j for i,j in zip(out,(a,b,h))]
            if u>m:
                assert a>0 and b==h==0
                if m>=23:
                    assert m*F0*a<51*z*old
                continue
            if old is not None:
                assert b<=old*rate
            A=F(M*(n+1)*(n+2),(q+1)*(q+2)*(q+3))/F0
            B=F0*F(q*(q-1)*(q-2),(M+1)*n*(n-1))
            assert z*h*D[1]==A*b*D[2]*F0 and F0*a*D[1]==z*B*b*D[0]
            H=(1+F(L,s))**4-1
            assert 0<=D[1]-D[0]<=H*D[1]
            assert 0<=D[2]-2*D[1]+D[0]<=H**2*D[1]
            rate=F(M*(n+1)*(s+q+L+4)**2,(q+1)*(q+2)*z*(L+1)*(L+2))*(1+F(L,s+1))**2
            old=b
    if m>=23:
        a,b,h=out
        assert (2-F(101,100*r))*b>F0*a/z+z*h/F0
    return out


def main():
    for k,z,offsets in ((19,7,(2,3,8,9,12,13)),(192,24576,(44,45,46,47,96,97,134,135))):
        count=0
        for basic,initial,ep,r,s in (("10","0",1,k+1,k),("01","1",1,k,k),
                                       ("01","0",0,k,k),("10","1",0,k,k+1)):
            expected={r+s+l:rows(k,z,ep,r,s,l) for l in offsets}
            for a in range(1,6):
                end="1" if initial=="0" else "0"
                extra=initial*a+end*(6-a)
                assert literal(basic,extra,k,z,expected)==expected
                count+=len(expected)
        print("PASS k",k,"z",z,"directions 4, splits 5, triples",count,flush=True)


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main()
