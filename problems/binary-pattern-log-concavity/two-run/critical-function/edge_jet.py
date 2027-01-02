"""Exact-polynomial local estimates for the finite-weight contact.
Only integer and Fraction arithmetic enters the certificates. Coordinates
are (x,y,w) = ((u-U)/H,(lambda-L)/J,v/V), on one polynomial chart.
"""
from fractions import Fraction as Q
from math import comb,factorial
from functools import lru_cache
from edge_contacts import CENTERS

# decimal common denominator, scales, degree, enlarged radius
D=10**15
H=10**13
J=16*10**12
V=27*10**8
M=21
R=38
S=2**200
O=(0,0,0)
def plus(*terms):
    q={}
    for c,t in terms:
        for a,b in t.items():q[a]=q.get(a,0)+c*b
    return q
def diff(q,axis):
    q1={}
    for a,b in q.items():
        h=a[axis]
        if h:q1[a[:axis]+(h-1,)+a[axis+1:]]=b*h
    return q1
def norm(q):return sum(map(abs,q.values()))
def mult(q,t):
    if len(t)<len(q):return mult(t,q)
    a=[[] for i in range(M+1)]
    for (x,y,z),b in t.items():
        for i in range(M+1-x-y-z):
            a[i].append((x,y,z,b))
    f={}
    for (x,y,z),b in q.items():
        for i,j,k,c in a[x+y+z]:
            s=(x+i,y+j,z+k)
            f[s]=f.get(s,0)+c*b
    return f
@lru_cache(None)
def stir(d):
    # elementary symmetric functions of 0,...,d-1 with alternating signs
    if d==0:return (1,)+(0,)*M
    a=stir(d-1)
    return (1,)+tuple(a[i]-(d-1)*a[i-1] for i in range(1,M+1))

def rows(k,X,Y,H=H,J=J):
    f=2*k+4
    denom=factorial(f)
    xmax=X//D
    assert X-H>xmax*D and X+H<(xmax+1)*D and Y>J
    dp=[D**i for i in range(f+1)]
    xpow=[[ (X-a*D)**i for i in range(f+1)] for a in range(xmax+1)]
    yn=[[comb(g,j)*Y**(g-j)*J**j for j in range(min(M,g)+1)]
            for g in range(xmax+1)]
    def row(i):
        # all coefficients multiplied by f! D^f
        q={}
        major=0
        for b in range(2):
            for g in range(min(xmax,(i-b)//2)+1):
                h=i-b-2*g
                d=h+i-1
                c=comb(i-b-g,g)*(denom//factorial(d))*dp[f-d-g-b]*V**b
                amax=min(h,xmax-g)
                # replace every sign by +, then use AM-GM for each falling power
                assert V%2==0
                major+=c*R**b*(Y+R*J)**g*sum(comb(h,a)*
                         (X-(a+g)*D+R*(H+(d-1)*(V//2)))**d for a in range(amax+1))
                sig=[(-1)**a*comb(h,a) for a in range(amax+1)]
                sums=[sum(z*xpow[a+g][d-j] for a,z in enumerate(sig))
                         for j in range(min(d,M-b)+1)]
                for w in range(min(d,M-b)+1):
                    c0=c*stir(d)[w]*V**w
                    for x in range(min(M-b-w,d-w)+1):
                        s=c0*comb(d-w,x)*H**x*sums[w+x]
                        for y in range(min(g,M-b-w-x)+1):
                            index=x,y,w+b
                            q[index]=q.get(index,0)+s*yn[g][y]
        return q,major
    return [row(i) for i in (k,k+1,k+2)]
def jet(k,X,Y,H=H,J=J):
    B=rows(k,X,Y,H,J)
    bs=B[1][0][O]
    assert bs>0
    j=k+1
    a={(0,i,0):sum(comb(j-g,g)*D**(j-g)*comb(g,i)*Y**(g-i)*J**i
                    for g in range(i,j//2+1)) for i in range(M+1)}
    az=a[O]
    ma=sum(comb(j-g,g)*D**(j-g)*(Y+R*J)**g for g in range(j//2+1))
    z={(0,i,0):comb(j,i)*Y**(j-i)*J**i*D**j for i in range(M+1)}
    mz=(Y+R*J)**j*D**j
    assert az>0
    assert (k+2)**3*(Y-J)**j*D**j>sum(comb(j-g,g)*D**(j-g)*(Y-J)**g for g in range(j//2+1))**2
    maxslots=max(5000,comb(M+3,3))
    def reduce_row(q,d):
        assert len(q)<=maxslots
        h={i:b*S//d for i,b in q.items()}
        assert norm(h)<10000*S
        return h
    x,y,w=[reduce_row(q,bs) for q,radius in B]
    A=reduce_row(a,az)
    Z=reduce_row(z,az**2)
    a2=mult(A,A)
    c=j*(k+3)
    u=plus((c-k-2,a2),((k+2)**2*S,Z))
    out=plus((1,mult(u,mult(y,y))),(-c,mult(a2,mult(x,w))))
    # scaled by c*S^4; radius-R majorant on the full polynomial
    bound=Q(((c-k-2)*ma**2+(k+2)**2*mz)*B[1][1]**2+
               c*ma**2*B[0][1]*B[2][1],c*az**2*bs**2)
    unit=c*S**4
    # l1 error of the low coefficients after division by unit.
    # 3 products, <=4 factors, telescope with norms <=10001 each.
    low=Q(12*maxslots*10001**3,S)
    def err(d,radius=1):
        assert 1<=radius<=R//3 and 0<=d<=2
        v=unit*(low*M**d*radius**M+bound*(M+1)**d*radius**(M+1)/R**(M+1))
        return -(-v//1)
    return out,unit,err

def center(k):return tuple(int(Q(s)*D) for s in CENTERS[k])
