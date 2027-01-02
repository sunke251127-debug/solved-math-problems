"""Exact local order of neighboring word lengths for a finite test block.
No conclusion about other columns, patterns or lengths outside the block.
"""
from math import comb
from phase_rows import tilings, row

def column(p,n,k):
    s=k+1
    out=[]
    for g in range(1+k//2):
        q=k-2*g
        a=sum((-1)**i*comb(q,i)*comb(n-p*(i+g),q+s) for i in range(q+1))
        out.append(a*comb(k-g,g))
    assert min(out)>0
    return out

def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):
            out[j+k]+=x*y
    return out

def evaluate(a,x,d=1):
    s=0
    w=1
    for u in reversed(a):
        s=s*x+u*w
        w*=d
    return s

def mapped(a,l,h):
    # (1+u)^d a((l+h*u)/(1+u)), x in (l,h) corresponds to u>0
    d=len(a)-1
    t=[sum(comb(j,i)*a[j]*l**(j-i) for j in range(i,d+1))*(h-l)**i
       for i in range(d+1)]
    return [sum(comb(d-i,k-i)*t[i] for i in range(k+1)) for k in range(d+1)]

def changes(a):
    r=[x>0 for x in a if x]
    return sum(i!=j for i,j in zip(r,r[1:]))

def check():
    p,k=8,31
    lo,hi=2650,2750
    left,right=8150,8400
    test=tilings(k+1,p,8266)
    last=None
    floor=None
    for n in range(lo,hi+1):
        a,b,c=[column(p,n,k+i) for i in (-1,0,1)]
        for i,y in enumerate((a,b,c),k-1):
            assert evaluate(y,8266)==row(test,i,i+1,n,0)
        X,Y=multiply(a,c),multiply(b,b)
        if last is not None:
            P,Q=last
            r=multiply(P,Y)
            s=multiply(X,Q)
            assert len(r)==len(s)
            diff=[x-y for x,y in zip(r,s)]
            assert evaluate(diff,left)<0<evaluate(diff,right)
            assert changes(mapped(diff,left,right))==1  # simple, unique
            den=10**6
            l,h=left*den,right*den
            while h-l>1:
                t=(l+h)//2
                if evaluate(diff,t,den)<0:
                    l=t
                else:
                    h=t
            if floor is not None:
                assert h<floor
            floor=l
            if n in (lo+1,2698,2699,hi):
                print("n, n-1, crossing bracket / 10^6",n,n-1,l,h)
        last=X,Y
    print("PASS p=8 k=31 direction IV, 303 exact row checks and 100 ordered simple switches")
    print("Restricted to 2650<=n<=2750 and 8150<=z<=8400.")

if __name__=="__main__":
    check()
