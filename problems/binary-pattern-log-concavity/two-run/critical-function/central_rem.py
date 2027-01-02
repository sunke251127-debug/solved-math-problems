"""Exact integer polynomial checks of the signed cardinal spline remainder theorem."""
from math import factorial,comb
from fractions import Fraction as Q
from spline_shift import B,f,weights

def twice_X(a,d,alpha2):
    # numerator for multiplication by 2(X+alpha), denominator power d+1 -> d+2
    # d denotes current degree of the coefficient polynomial in the series index
    out=[0]*(len(a)+1)
    for i,v in enumerate(a):
        out[i]+=(2*i+alpha2)*v
        out[i+1]+=(2*(d+1-i)-alpha2)*v
    return out

def root_coeff(d):
    q=[1]
    for j in range(1+d%2,d,2):
        q=[x+j*j*y for x,y in zip(q+[0],[0]+q)]
    return q
def all_rows(limit=481,steps=10):
    # vectors with leading and trailing coordinates included, denominator d! 2^d
    jac=[[1],[2]]
    kernels=[]
    total=0
    for d in range(limit+1):
        n=d//2;e=d%2
        fac=factorial(d)*2**d
        if d>=2:
            prev=twice_X(jac[-2],d-2,1+e)
            raw=twice_X(prev,d-1,1+e)
            assert len(raw)==2*n+1 and sum(raw)==fac and min(raw)>=0
            jac.append(raw)
            if d<42:
                w=weights(d)
                assert all(w.get(i-n,0)*fac==x for i,x in enumerate(raw))
        row=[[0]*n+[fac]+[0]*n]
        c=root_coeff(d)
        for m in range(1,min(n,steps)+1):
            r=d-2*m
            # independent positive Euler recurrence
            q=[(d-1)**2*x for x in kernels[d-2][m-1]]
            if m<n:
                v=twice_X(kernels[d-2][m],r-2,1+e)
                t=twice_X(v,r-1,1+e)
                assert len(t)==len(q)
                q=[a+b for a,b in zip(q,t)]
            assert q==q[::-1] and min(q)>0
            assert sum(q)==c[m]*factorial(r)*2**r
            # exact identity: K_(m-1) + Delta K_m = c_(m-1) J_(d-2m+2)
            prev=row[-1]
            assert len(prev)==len(q)+2
            v=[0,0]+q+[0,0]
            assert all(prev[i]+v[i]-2*v[i+1]+v[i+2]==c[m-1]*b
                       for i,b in enumerate(jac[r+2]))
            total+=len(prev)
            row.append(q)
        kernels.append(row)
        if d>=12:kernels[d-5]=None
    print("PASS kernel coefficients",total,"d=0..",limit,"m<=",steps,flush=True)
def sample():
    total=0
    for p in (2,5,12):
        for h in (0,1,3,6,11):
            for l in (2,4,7,10,13,16):
                d=h+l;c=root_coeff(d)
                for N in range(0,p*(h+4)+1):
                    u=Q(N,p)
                    t=u-Q(d-1,2*p)
                    val=B(p,h,l,N)
                    q=0
                    for m in range(l//2+1):
                        q+=Q((-1)**m*c[m]*factorial(d-2*m),factorial(d)*(2*p)**(2*m))*f(h,l-2*m,t)
                        if 2*m+2<=l:assert (-1)**m*(q-val)>=0
                        if m==d//2:assert q==val
                        total+=1
    print("PASS alternating comparisons",total)
if __name__=="__main__":all_rows();sample()
