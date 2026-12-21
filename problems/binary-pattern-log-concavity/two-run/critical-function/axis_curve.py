"""Exact endpoints, integer thresholds and rounding margins for 16-axis.md."""
from fractions import Fraction as F
from pathlib import Path
from grid_checks import compiled, evaluate
import axis_offset


def reference(m,x):
    a,b=x.as_integer_ratio()
    c,d,u,w=1,b,0,b
    for j in range(2,m):
        c,d,u,w=d,b*d+a*b*c,w,b*(w+d)+a*b*u
    q=F(m,m+1)
    gap=q*m*F((a*b)**(m-1),d*d)
    mu=F(w,d)
    return q-gap,gap*mu,mu

def band(K):
    m=K+1+(K%2==0)
    a,b=70,810
    while b-a>1:
        mid=(a+b)//2
        if reference(m,mid)[1]>F(".26"):b=mid
        else:a=mid
    d,s,u=reference(m,b)
    assert s>F(".26") and u>F("4.3") and d>F(".92")
    assert b*70<K*K
    d,s,u=reference(m,F(m*m,25))
    assert d<0 and s<F(m*56,m+1)
    return b

def thresholds(rows):
    delta=F("3.4e-8")
    b0=F("2.5e-5")
    minimum0,minimum1,ratio=F(1),F(1),F(1000)
    for K in range(88,278):
        b=band(K)
        m=K+1+(K%2==0)
        p,x,y,z=next(rows)
        assert (p==55)==(K>=232)
        assert 70<x<b
        d,s,_=reference(m,x)
        assert F(".08")<s<F(".12")
        if p>55:
            lo,hi,u,v,c,_=y
            gap=lo-d-max(abs(s+u),abs(s+v))**2/F(".30")-min(0,c)**2/F(".16")
            assert gap>delta,(K,float(gap))
            minimum0=min(minimum0,gap)
        lo,hi,u,v,c,_=z
        g=d-hi
        minimum1=min(minimum1,g)
        R=F(190,8*(K+1)**2*p**2)
        eps=2*delta+R
        assert eps<F("1.1e-6")
        if K<=211:
            assert c>F(".01")
            # sqrt(2 m (g-delta-R)) > 2.5e-5 + .000011 + 2 sqrt(2 eps / 45)
            y0=F(".30")*(g-delta-R)
            h=b0+F(".000011")
            z0=8*eps/45
            assert y0-h*h-z0>0 and (y0-h*h-z0)**2>4*h*h*z0,(K,float(y0),float(z0))
            ratio=min(ratio,y0/(2*h*h+2*z0))
        else:
            assert g>F(".00014")
    assert next(rows,None) is None
    print("PASS 190 upper endpoints, slopes and negative references")
    assert minimum0>F("1.2e-6") and minimum1>F("2.2e-7")
    print("PASS positive lower margin > 1.2e-6 and cut deficit > 2.2e-7")
    print("PASS all support and rounding tests")
    assert ratio>F(2)

def audit(stdout):
    lines=stdout.strip().splitlines()[::-1]
    points=[]
    for panel in (1100,1300,1375,1425,1475,1525,1575):
        counts=[]
        for which in ("slope","rank"):
            n=0
            for direction in range(4):
                h=lines.pop().split()
                assert h[:3]==[which,str(panel),str(direction)]
                n+=int(h[3])
                assert int(h[3])+int(h[4])>0
                if which=="slope":
                    assert F(h[5])>=F(".005")
                else:
                    assert F(h[5])>=F(".2" if direction else ".6")
            counts.append(n)
        h=lines.pop().split()
        assert h[:2]==["hess",str(panel)] and int(h[2])+int(h[3])>0
        print("PASS panel",panel,"slope",counts[0],"rank",counts[1],"Hessian",h[2])
        while lines and lines[-1].startswith("center "):
            points.append(lines.pop().split())
    assert not lines
    pts=iter(points)

    def center(K,p,z):
        h=next(pts)
        assert h[:4]==["center",str(K),str(p),str(z)] and len(h)==10
        u=list(map(F,h[4:]))
        assert all(a<b for a,b in zip(u[::2],u[1::2]))
        return u

    def records():
        cuts=Path(__file__).with_name("two_curve_cuts.txt").read_text(encoding="utf8").splitlines()
        for K,row in zip(range(88,278),cuts,strict=True):
            k,p,z,_,_=map(int,row.split())
            assert k==K and p>=55
            y=center(K,p-1,z) if p>55 else None
            yield p,F(z,10**6),y,center(K,p,z)
        assert next(pts,None) is None
    thresholds(records())


def verify_curves(file):
    cuts=Path(__file__).with_name("two_curve_cuts.txt")
    with compiled("two_curve.cpp") as exe:
        offset=Path(__file__).with_name("two_offset_cuts.txt")
        result=evaluate(exe,file,cuts,offset)
    audit("\n".join(row for row in result.splitlines() if not row.startswith("offset ")))
    axis_offset.verify(row for row in result.splitlines() if row.startswith("offset "))
