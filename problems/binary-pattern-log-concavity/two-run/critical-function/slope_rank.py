"""Finite places proving linear independence of the directional asymptotic data.
This file only needs small extension fields. The large resultants are certified separately.
"""
from math import factorial,comb
from itertools import product
from flint import fq_default_ctx,fmpz_mod_poly_ctx,fq_default_poly_ctx,nmod_mat
from tie_jets import stir
import edge_modular as e

FACTORS={
 114:(786433,[120714,282667,741800,507108,510283,285138,737475,486957,689184,408027,476617,77616,538460,761546,654468,616881,7862,309065,1]),
 116:(5767169,[4500565,957011,5036484,540873,168917,4447792,3043714,2298343,5631632,1360877,3570515,815478,1110321,2430412,3241967,2888392,103331,3429966,4703083,4201492,4240568,655185,3078423,236320,333389,3641340,1])}

def place(k):
    p,m=FACTORS[k]
    mod=fmpz_mod_poly_ctx(p)(m)
    assert mod.is_irreducible()
    K=fq_default_ctx(modulus=mod,fq_type="FQ_NMOD")
    x=K.gen()
    r=fq_default_poly_ctx(K)
    e.K=k;e.P=p;e.setup()
    def val(a):
        t=K(0)
        for c in reversed(a):t=t*x+c
        return t
    q,w,z=(r(list(map(val,b))) for b in e.rows)
    a,b,c=(r([val(e.derivative(f)) for f in t]) for t in e.rows)
    F=r(e.R)*w*w-r(e.S)*q*z
    Fx=2*r(e.R)*w*b-r(e.S)*(a*z+c*q)
    T=F.gcd(Fx)
    assert T.degree()==1
    l=-T[0]/T[1]
    assert F(l)==Fx(l)==0 and F.derivative()(l)!=0
    assert all(t!=0 for t in (l,q(l),w(l),z(l),r(e.A)(l))) and x!=24
    return p,K,x,l

def data(k):
    p,K,x,l=place(k)
    O=K(0)
    dims=sorted((t for t in product(range(4),repeat=3) if sum(t)<=3),key=sum)
    def mult(a,b):
        c={}
        for (i,j,t),v in a.items():
            for (d,g,h),w in b.items():
                r=i+d,j+g,t+h
                if sum(r)<=3:c[r]=c.get(r,O)+v*w
        return c
    def complement(a,b):
        assert b[0,0,0]!=0
        v={}
        for t in dims:
            z=a.get(t,O)
            for s,h in v.items():
                r=tuple(i-j for i,j in zip(t,s))
                if r in b:z-=b[r]*h
            v[t]=z/b[0,0,0]
        return {t:(k+1)*(int(not sum(t))-w) for t,w in v.items()}
    def row(i):
        t={}
        for h in (0,1):
            for j in range(25):
                d=2*i-1-h-2*j
                B=comb(i-h-j,j)*pow(factorial(d),-1,p)%p
                m=i-h-2*j
                R=[sum(((x-j-a)**(d-r))*((-1)**a*comb(m,a)%p) for a in range(25-j)) for r in range(4)]
                for a,b,c in dims:
                    if b>j or c<h:continue
                    r=d-c+h
                    w=B*stir(d)[c-h]*comb(r,a)*comb(j,b)%p
                    t[a,b,c]=t.get((a,b,c),O)+w*R[a+c-h]*l**(j-b)
        return t
    a,b,c=map(row,(k,k+1,k+2))
    G=complement(mult(a,c),mult(b,b))
    def mass(g):
        return {(0,t,0):sum((comb(i,t)*v%p)*l**(i-t) for i,v in enumerate(g) if i>=t) for t in range(4)}
    D=complement(mass(e.R),mass(e.S))
    assert G[0,0,0]==D[0,0,0] and G[1,0,0]==0
    C=G[2,0,0]
    B=-G[0,1,0]
    A=D[0,1,0]+B
    assert C!=0 and B!=0 and A!=0
    rho=-G[1,1,0]/(2*C)
    b=G[0,0,1]/A
    y=rho*b-G[1,0,1]/(2*C)
    E=C/A
    T=G[0,2,0]-G[1,1,0]**2/(4*C)
    I=G[0,1,1]-G[1,1,0]*G[1,0,1]/(2*C)
    J=G[0,0,2]-G[1,0,1]**2/(4*C)
    H=D[0,2,0]
    c=(J+b*I+(T-H)*b*b)/A
    sigma=2*l*B/A;d=sigma-2*l
    tau=(2*B*b-G[0,0,1]+I*d+2*T*b*d-2*H*b*sigma)/A
    chi=(B*(2*sigma-3*l)+T*d*d-H*sigma**2)/A
    gamma=x+rho*d
    w=sum(i*v*y**(i-1)*b**j for (i,j,h),v in G.items() if i and i+j+h==3)
    guard=rho*(c+E/4)-w/(2*C)-G[3,0,0]/(8*C)
    return p,[K(1),x,l,b,y,c,E,A,B,rho,sigma,tau,chi,gamma,guard,B/A,1/E,1/A]

def column_data():
    import critical100 as c
    from column_value import slope_poly
    p=31
    f=fmpz_mod_poly_ctx(p)([i%p for i in slope_poly()])
    mod,= [h for h,s in f.factor()[1] if h.degree()==87]
    assert mod.is_irreducible()
    K=fq_default_ctx(modulus=mod,fq_type="FQ_NMOD")
    x=K.gen()
    r=fq_default_poly_ctx(K)
    P=c.primary(4)
    def spec(H):
        a=[K(0)]*(1+max(b for i,b,t in H))
        for (i,b,t),v in H.items():
            if not t:a[b]+=x**i*(v%p)
        return r(a)
    main=spec(P);du=spec(c.diff(P,0))
    h=main.gcd(du)
    assert h.degree()==1
    l=-h[0]/h[1]
    D={}
    for i,j,t in product(range(4),repeat=3):
        if i+j+t<=3:
            D[i,j,t]=sum((x**(a-i)*l**(b-j)*(comb(a,i)*comb(b,j)*v%p)
                          for (a,b,h),v in P.items() if h==t and a>=i and b>=j),K(0))
    assert D[0,0,0]==0 and D[1,0,0]==0
    A=-D[0,1,0];C=D[2,0,0]
    assert A!=0 and C!=0
    b=D[0,0,1]/A
    y=-(D[1,0,1]+D[1,1,0]*b)/(2*C)
    E=C/A
    second=(D[0,2,0]*b**2+D[0,1,1]*b+D[0,0,2]-C*y*y)/A
    w=sum(i*v*y**(i-1)*b**j for (i,j,t),v in D.items() if i and i+j+t==3)
    guard=-(D[1,1,0]*(second+E/4)+w+D[3,0,0]/4)/(2*C)
    return p,[K(1),x,l,b,y,second,E,guard,1/E]

def check(k):
    p,X=column_data() if k==3 else data(k)
    a=[list(map(int,c.to_list())) for c in X]
    t=nmod_mat(a,p)
    print("k",k,"prime",p,"dimensions",len(a),len(a[0]),"rank",t.rank(),flush=True)
    assert t.rank()==len(a)==(9 if k==3 else 18)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    for k in (3,114,116):check(k)
    print("PASS affine rank of local critical data")
