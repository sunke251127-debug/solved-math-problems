"""Parity kernel theorem for p=4. Integer certificates on infinite quadrants."""
from math import comb
from functools import lru_cache
from last_space import deltas
from all_short import test,samples

@lru_cache(None)
def g(h,t):
    return comb(h+t-1,t) if t>=0 else 0
@lru_cache(None)
def u(h,i):
    return sum(g(h,i-t) for t in range(4))
def W(i,j,h):
    return g(h,i-3)*u(h,j)+u(h,i)*g(h,j-3)
def K(i,j):
    return g(3,i)*u(3,j-1)+u(3,i-1)*g(3,j)
@lru_cache(None)
def J(i,j):
    return sum(min(t-1,4)*(W(i,j-t,2)-W(i-t,j,2)) for t in range(2,j+1))+K(i,j-4)-K(i-4,j)
@lru_cache(None)
def B(i,j):
    return W(i,j-4,4)-W(i-4,j,4)
def F(i,j):
    def d(k):return sum(u(2,k-a) for a in range(4))
    return g(2,i-2)*d(j)+d(i)*g(2,j-2)
def alt(f,i,j):
    return sum((-1)**a*f(i-a,j+a) for a in range(i+1))
def check2(name,fn,exclude):
    # i, k such that j=i+k. i>=0, k>=0. Separate parities of both.
    axes=[[v] for v in range(16)]+[list(range(v,v+20,2)) for v in (16,17)]
    cnt=0
    for I in axes:
        for H in axes:
            if exclude(I[0],H[0]):
                assert len(I)==len(H)==1
                continue
            grid=[[fn(i,i+h) for i in I] for h in H]
            rows=[list(deltas(v)) for v in grid]
            vals=[list(deltas(v)) for v in zip(*rows)]
            assert min(map(min,vals))>=0, (name,I[0],H[0],min(map(min,vals)))
            cnt+=len(I)*len(H)
    print("PASS",name,cnt)
    return cnt
def check():
    # Constant parity charts. Shifting the call by 1 in the relevant variables
    # avoids deleting an infinite boundary slice.
    total=check2("F unimodal",lambda i,j:F(i+1,j+1)-F(i,j+2),lambda i,h:2*i+h==0)
    for fun,start in [(J,5),(B,7)]:
        total+=check2(fun.__name__+" skew",lambda i,j:fun(i,j+1),lambda i,h:2*i+h+1==start)
        total+=check2(fun.__name__+" alternating",lambda i,j:alt(fun,i,j+3) if (j-i)%2==0 else 0,lambda i,h:2*i+h+3==start)
        for sign in [1,-1]:
            count=0
            for I in [[t] for t in range(2,16)]+[list(range(v,v+20,2)) for v in (16,17)]:
                if 2*I[0]+1==start:continue
                row=[2*fun(a-1,a+1)+sign*alt(fun,a,a+1) for a in I]
                assert min(deltas(row))>=0
                count+=len(I)
            print("PASS",fun.__name__,"middle",sign,count)
            total+=count
    assert [J(i,5-i) for i in range(3)]==[2,1,-1]
    assert [B(i,7-i) for i in range(4)]==[1,0,0,1]
    print("PASS kernel certificate entries",total)
    print("PASS even-centre differences",sum(test(4,r) for r in [0,1]))
    print("PASS literal (p, split, direction, n, z, k) checks",samples((4,)))
if __name__=='__main__':
    if not __debug__:raise SystemExit("requires assertions")
    check()
