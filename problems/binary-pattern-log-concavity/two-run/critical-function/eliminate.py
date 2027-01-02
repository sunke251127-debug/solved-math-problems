"""Exact integer interpolation certificates for two quartic eliminants.
No symbolic algebra package. Coefficients in y are stored in increasing order.
"""
from math import factorial
from finite import poly,diff
from regular import add,scale

def total(*items):
    t=[0]
    for q in items:t=add(t,q)
    return t

def syl(a,b):
    # Resultant including the nominal leading zero coefficients at specializations.
    p,q=len(a)-1,len(b)-1
    M=[[0]*j+a[::-1]+[0]*(q-1-j) for j in range(q)]
    M.extend([0]*j+b[::-1]+[0]*(p-1-j) for j in range(p))
    order=p+q
    prev=sgn=1
    for j in range(order-1):
        i=next((i for i in range(j,order) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[j],M[i]=M[i],M[j];sgn=-sgn
        row=M[j];u=row[j]
        for h in range(j+1,order):
            v=M[h][j]
            for k in range(j+1,order):
                t=M[h][k]*u-v*row[k]
                assert t%prev==0
                M[h][k]=t//prev
        prev=u
    return M[-1][-1]*sgn

def A(m,L,x):
    return [(L+2*m)*x*x,x*x-(m*m+1)*x,-L-2*m*x,m*m]

def pair(m,L,x):
    # y' = ((1+x)y+2x)/(1+x+2y)
    u=[2*x,1+x]
    v=[1+x,2]
    b=A(m+2,L,x)
    C=total(*(scale(poly(poly(j,k),l),s) for j,k,l,s in
              [(v,v,v,b[0]),(u,v,v,b[1]),(u,u,v,b[2]),(u,u,u,b[3])]))
    assert len(C)==4
    return syl(A(m,L,x),C)

def second(m,L,x):
    H=[-x*x,0,1]
    H2=poly(H,H)
    Y=[add(scale(poly([1,-1],[x,1]),(m-1)*x),scale(H,-x)),
       poly([-x,m],H),
       add(scale(poly([1,1],[-x,1]),(m+1)*x),scale(H,-x))]
    b=[0]*7
    a=scale(H,-2*L)
    for l,t,w in zip([m-1,m,m+1],Y,[-1,2,-1]):
        a=add(a,scale(t,w*l))
        h=total(scale(poly(t,H),1-3*x),scale(H2,(l*l-1)*x),scale(poly(t,t),-1))
        u=add(t,scale(H,(l-1)*L))
        B=total(scale(add(scale(poly(t,H),L*L-2*L),scale(h,3)),l*(l-1)),
                scale(poly(u,u),-3*l),scale(H2,-l*(l*l-1)))
        b=add(b,scale(B,w))
    assert a==scale(A(m,L,x),2)
    assert len(b)==7
    return syl(A(m,L,x),b)

def interpolate(v):
    # Return degree! times the coefficients obtained from samples at x=0..degree.
    D=len(v)-1
    out=[0]*(D+1)
    h=[1]
    for i,t in enumerate(diff(v)):
        out=add(out,scale(h,t*(factorial(D)//factorial(i))))
        h=poly(h,[-i,1])
    return out

def check(fun,dm,dL,dx,lo,one,d,leading):
    for m in range(2,3+dm):
        for L in range(2,3+dL):
            q=interpolate([fun(m,L,x) for x in range(dx+1)])
            assert not any(q[:lo]+q[d+1:])
            assert q[d]==leading(m,L)*factorial(dx)
            for i in range(one):
                assert sum(q)==0
                q=[j*v for j,v in enumerate(q) if j]
    print("PASS",fun.__name__,"integer grid",dm+1,dL+1,dx+1,"x factors",lo,one,"degree",d)
def main():
    check(pair,12,6,21,4,6,15,lambda m,L:24*(m+1)**2*(3*L*m+3*L+4*m*m+8*m+6)**2)
    # L-degree at x=L^2 is at most 6+2*21=48.
    assert all(pair(m,L,L*L)==0 for m in range(2,15) for L in range(2,51))
    print("PASS tie factor x-L^2")
    check(second,24,12,30,8,4,16,lambda m,L:-3888*m**4*(L+m)**2*(m-1)**4*(m+1)**4)
    # Integer inequalities in the height argument.
    assert (1024*1024**2)**80 < 8**(1024-5)
    assert 12*14**6*16**7*8 < 1024**6
    assert sum(7**k*(factorial(25)//factorial(k)) for k in range(26))>1024*factorial(25)
    print("PASS two residual quartics, size and degree bounds")
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    main()
