"""Independent integer checks of the coefficient transport used in 03-all-pair.md."""
from math import comb
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q

@lru_cache(160000)
def D(p,s,q,x):
    assert s>=0 and q>=0 and x>=0
    return sum((-1)**j*comb(q,j)*comb(s+q+x-p*j,s+q) for j in range(min(x//p,q)+1))

def W(r,i):
    assert 0<=2*i<=r
    return comb(r-i,i)

def run():
    weighted,unweighted=0,0
    bounds={(0,0):3072,(1,-1):11520,(-1,1):3072,(-2,2):31104,(0,-1):5376,(-1,0):12231}
    stronger={(0,-1):21504,(-1,0):24960}
    assert 8*6*28*16<=stronger[0,-1]
    assert 2*Q(6,5)**2*5*24*26*Q(5,3)**2<=stronger[-1,0]
    assert sum(stronger.values())<=65536
    for sh,b0 in bounds.items():
        if sum(sh):weighted+=b0
        else:unweighted+=b0
    assert weighted<=32768 and unweighted<=65536
    assert 8*6*64<=3072 and 8*60*8*6*4//8<=11520
    assert 8*6*28*4<=5376
    assert 2*Q(6,5)**2*5*24*26*Q(49,36)<=12231
    assert 24*Q(5,3)**3*Q(4,3)+1<=150
    assert 4**3*2*3**5<=31104 and 4**2*3*4**3<=3072
    cnt=Counter()
    for p in [2,3,4,5,6,9,11,19,37,64]:
        l=p-2
        for k in list(range(1,18))+[24,36]:
            for eps,rho,d in [(1,1,0),(1,0,0),(0,0,0),(0,0,1)]:
                s=k+d
                for a in range(eps+1):
                    r=k+rho-a
                    for b in range(eps+1):
                        rp=k+rho-b
                        for i in range((r-1)//2+1):
                            q=r-2*i
                            for j in range((rp+1)//2+1):
                                qp=rp-2*j
                                delta=(i-j)*l+b-a
                                lo=max(-2,2-delta)
                                for x in {lo,lo+1,lo+2,lo+3,lo+8,lo+2*k,lo+k*p,max(lo,delta//7-1),max(lo,delta//7)}:
                                    y=x+delta
                                    if i<=j:
                                        if q>=8*(qp+2):
                                            sh=(1,-1)
                                            assert j-i>=3 and q<=4*(j-i-1)
                                            assert x+2-l>=max(y-2,(j-i-1)*l)
                                        else:
                                            sh=(0,-1) if qp==-1 else (0,0)
                                            if qp==-1:assert x>=y+l-1
                                        key='left'+str(sh)
                                    elif y+1<=8*(x+1):
                                        sh=(0,0)
                                        key='balanced'
                                    elif l<=2:
                                        assert l>=1 and i-j>=3-l and y>=2
                                        sh=(l-3,3-l)
                                        key='small'+str(l)
                                    elif i-j<=5:
                                        sh=(-1,0)
                                        assert 5*y<=6*(i-j)*l and 7*x<=5*l
                                        den=D(p,s,q+2,x+l)
                                        assert den*24*26>=l**4*k*D(p,s-1,q-1,x+2)
                                        key='discard'
                                    else:
                                        sh=(-1,1)
                                        assert y-l>=3*(x+2)+2*(l-2)
                                        assert s+qp-2<=3*(s-1)
                                        key='move'
                                    h,m=i+sh[0],j+sh[1]
                                    w1=W(r-1,i)*W(rp+1,j)
                                    w2=W(r,h)*W(rp,m)
                                    top=w1*D(p,s-1,q-1,x+2)*D(p,s+1,qp+1,y-2)
                                    bot=w2*D(p,s,r-2*h,x-l*sh[0])*D(p,s,rp-2*m,y-l*sh[1])
                                    if sum(sh):
                                        assert sum(sh)==-1
                                        assert top*(p*k)**2<=stronger[sh]*bot
                                        top*=(p+k)**2
                                    assert 0<top<=bounds[sh]*bot, (key,p,k,eps,rho,d,a,b,i,j,x,y,top,bot)
                                    cnt[key]+=1
    assert len(cnt)==8
    print("PASS coefficient-transport inequalities",sum(cnt.values()))
    for name,v in sorted(cnt.items()):print(name,v)
    print("PASS aggregate constants",unweighted,weighted,sum(stronger.values()))
if __name__=='__main__':
    if not __debug__:raise SystemExit("requires assertions")
    run()
