"""Certified finite upper obstructions for the envelope. No candidate generation required.
Input columns P,p,k,n,floor(z*10**5) in window_contacts.txt.
The last field must give a strict bracket, and is rechecked, never trusted.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from sys import argv
from critical import critical

S=10**5
def rows(n,p,i):
    N=n-1
    tmax=N//p
    assert tmax<i//2
    out=[0]*(tmax+1)
    for q in range(tmax+1):
        x=N-p*q
        d=2*i-2-2*q
        if x<d:continue
        b=comb(x,d)
        # t=g+a, first the term with eps=1 then the term with eps=0
        c=comb(i-q,q)
        for g in range(q,-1,-1):
            if not b:break
            a=q-g
            y=b*(x-d)//(d+1)
            # c=C(i-g,g)C(i-2g,a).
            h=c*(i-g-q)//(i-g)
            out[g]+=(-1 if a%2 else 1)*(h*b+c*y)
            if not g:break
            b=y*(x-d-1)//(d+2)
            d+=2
            c=c*(i-g+1)*g//((a+1)*(i-g-q+1))
    assert min(out)>=0 and out[0]>0
    return out

def weigh(r,z,D):
    w=[c*z**i*S**(D-i) for i,c in enumerate(r)]
    assert D>=len(r)-1
    return w
def pack(r,shift,up):
    bits=640
    w=[-(-a>>shift) if up else a>>shift for a in r]
    assert min(w)>=0 and sum(w)<1<<145
    return int.from_bytes(b''.join(j.to_bytes(bits//8,'little') for j in w),'little')
def unpack(n,d):
    b=n.to_bytes((d+1)*80,'little')
    return [int.from_bytes(b[i:i+80],'little') for i in range(0,len(b),80)]
def shift_one(r):
    # descending in-place Horner; r -> r(1+x)
    for i in range(len(r)-2,-1,-1):
        for j in range(i,len(r)-1):r[j]+=r[j+1]
    return r
def sg(x):return (x>0)-(x<0)

def compare(r,c,z,D,k,reverse=False):
    j=k+1
    w=[weigh(a,z,D) for a in r]
    R=weigh(c,z,(j+1)//2)
    V=z**j*S
    if not reverse:assert (k+2)**3*V>sum(R)**2
    sh=[max(0,sum(q).bit_length()-126) for q in w]
    t=max(0,sum(R).bit_length()-126,(V.bit_length()-252+1)//2)
    b=(k+1)*(k+3)
    lo=b*sum(R)**2*sum(w[0])*sum(w[2])
    hi=((b-k-2)*sum(R)**2+(k+2)**2*V)*sum(w[1])**2
    def derivative_check():
        # Upper bound on F(1+x), or lower bound on its reversed polynomial. All
        # coefficients are nonnegative. 640-bit slots leave carry slack.
        g=pack(w[0],sh[0],reverse);h=pack(w[1],sh[1],not reverse);i=pack(w[2],sh[2],reverse)
        a=pack(R,t,not reverse);aa=pack(R,t,reverse)
        v=(V>>(2*t)) if reverse else -(-V>>(2*t))
        assert v<1<<253 and k<=1000 and b<1<<20
        l=b*aa*aa*g*i
        m=((b-k-2)*a*a+(k+2)**2*(v<<(640*j)))*h*h
        d=j+2*D
        left=unpack(l,d);right=unpack(m,d)
        q=[(y<<(max(2*sh[1]-sh[0]-sh[2],0)))-
                     (x<<(max(sh[0]+sh[2]-2*sh[1],0)))
                     for x,y in zip(left,right)]
        if reverse:q=[-x for x in reversed(q)]
        shift_one(q)
        # For the reversed comparison we negate first. Check derivative < 0 on x in [0,1/20] by the constant plus all positive terms.
        v=0
        for a in range(len(q)-1,1,-1):v=-(-v//20)+a*max(0,q[a])
        assert q[1]+max(0,-(-v//20))<0
    return sg(hi-lo),derivative_check

def density(p,end):
    h=Q(12011,1000)+Q(21,p)
    e=Q(8924,10000)-(Q(111,100)+Q(7,p))/p
    x=1-h/p
    D=10**25
    def interval(n):
        if not n:return D,D
        z,w=interval(n//2)
        m=x.numerator if n%2 else 1
        l=D*(x.denominator if n%2 else 1)
        return z*z*m//l,-(-w*w*m//l)
    l,r=map(lambda v:Q(v,D),interval(p))
    assert 0<x<1 and 0<l<r<1 and 0<e<1
    y0=l/(1-l)**2;y1=r/(1-r)**2
    a=1-h*l/(1-l);b=h/2-a
    assert b>0 and a>0
    M=1+e*a+(1-e)*h/2
    N=x+e*(x-h*h*y1)+b*b*e*(1-e*e)
    assert M*M<N
    assert (1-e*e)*x*x*p*p<4*e*e*h*h*y0*end
def single(P,p,k,n,z):
    assert p==max(55,P) and k%2==0 and 110<=k<=540
    j=k+1
    c=[comb(j-g,g)*P**(j-2*g) for g in range(j//2+1)]
    ws=[rows(n,p,i) for i in (k,k+1,k+2)]
    D=(n-1)//p
    l,chk=compare(ws,c,z,D,k)
    h,_=compare(ws,c,z+1,D,k)
    assert l>0>h,(P,p,k,n,z,l,h)
    chk()
    _,left=compare(ws,c,z,D,k,True)
    left()
    density(p,Q(21*z,20*S))

def table():
    f=Path(__file__).with_name("window_contacts.txt")
    rows=[tuple(map(int,q.split())) for q in f.read_text(encoding="ascii").splitlines()]
    assert [a[0] for a in rows]==list(range(35,2625))
    return rows

def work(row):
    single(*row)
    return row[0]

def main(jobs):
    tab=table()
    from multiprocessing import Pool
    with Pool(jobs) as pool:
        for P in pool.imap(work,tab,chunksize=4):
            if P<=60 or P%200==0 or P in (898,899,1331,1332,2622,2623,2624):
                print('verified',*tab[P-35],flush=True)
    least=tab[56-35][-1]
    for w,t in zip(tab,tab[1:]):
        assert (w[0]<56 and t[-1]+1<w[-1]) or (w[0]>=56 and w[-1]+1<t[-1])
        assert w[2]>=t[2] and (w[0]<73 or w[2]-t[2]<=2)
    for P in range(8,36):
        j,(l,h)=critical(P)
        if P<34:assert h*S<least
        if P==34:assert l*S>least+1 and h*S<tab[0][-1]
        if P==35:assert l*S>tab[0][-1]+1
        print('odd upper',P,j,(l*S)//1,flush=True)
    print("PASS",len(tab),"finite contacts, root brackets and obstruction to infinity; monotonicity of proposed upper bounds")

if __name__=='__main__':
    if not __debug__:raise SystemExit("use assertions")
    main(int(argv[1]) if len(argv)>1 else 2)
