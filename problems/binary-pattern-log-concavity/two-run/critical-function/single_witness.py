"""Single-cutoff failure witnesses for all K>=124 on [73,200]."""
from check_single_local import Q,V,Path,run,TemporaryDirectory,compile_local,Trial,odd,os
from effective_analytic import constants
from discrete_small import short,expneg
from math import factorial,isqrt
from functools import lru_cache

def ref(k,n):
    j=k+1-k%2
    return min(Q(k+1,k+2),Q(j+1,j+2)*(1-odd(j,2*n)[0]))
def finite(exe):
    a=124
    for k in (144,180,224,286,383):
        data="".join(f"{k} {m} {m+8}\n" for m in range(584,640,8))
        r=run([str(exe)],input=data,text=True,capture_output=True)
        if r.returncode:
            print(r.stderr);r.check_returncode()
        T=list(map(Trial,r.stdout.splitlines()))
        assert [(w.k,w.m,w.n) for w in T]==[(k,m,m+8) for m in range(584,640,8)]
        assert all(Q(20,100)<Q(w.x,1024*k)<Q(22,100) for w in T)
        d=ref(a,640)-max(w.top+w.width*w.h for w in T)
        assert d>0,(k,float(d))
        print("K",a,k,"witness",k,"margin units 1e-6",int(10**6*d),flush=True)
        a=k+1
    assert a==384
def inverse_root(x,upper):
    h=10**13
    return Q(isqrt(h*h*x.denominator//x.numerator)+upper,h)
@lru_cache(None)
def thermal(t):
    h=10**14
    b=sum(t**k/factorial(k) for k in range(101))
    a=1/(b+2*t**101/factorial(101))
    x=Q(int(a*h),h);y=Q(int(h/b)+1,h)
    assert 0<x<y<Q(1,100000)
    return t*x/(1-x),t*y/(1-y),t*t*x/(1-x)**2,t*t*y/(1-y)**2
def density(t,l,h):
    a,b,c,d=thermal(t)
    G=1+t*V;g=1-t*V
    e=inverse_root(1+4*h*d/g**2,0)
    f=inverse_root(1+4*l*c,1)
    assert t/2>G and Q(3,5)<e<f<1
    M=G+t/2-e*(t/2-G+a)
    omega=1-(t*V)**2
    var=omega+e*(omega-d)+(t/2-G+a)**2*f*(1-f**2)
    return M*M/var
def limit():
    a=Q(1)
    for i in range(640,1600):
        t=Q(121,10) if i<880 else Q(25,2) if i<1160 else Q(13)
        u=density(t,Q(i,8),Q(i+1,8))
        d=ref(124,i+1)-u
        assert d>0,(i,t,float(d))
        a=min(a,d)
    print("PASS 80..200 density 960 cells, margin units 1e-6",int(a*10**6),flush=True)
def sides():
    short(200)
    assert 1+Q(35,200)>Q(35,100)*(3+Q(5,240))+Q(3,240)
    t=Q(200)
    eta=t*t*expneg(t)/(1-expneg(t))**2
    assert 2*(1+t*V)+200*t*eta/(1-t*V)**2<Q(2002,1000)
    # bound A, and B^2(1-Aq) and B^2(1-Aq/(1+q)) by expansion
    q=Q(1,240)
    c=Q(38,100)
    assert 2*c-Q(3,4)>q*(c+Q(1,4))+c*q*q+c*c*q**3
    assert c*q<Q(1,100)
    # t0=12.011, both flanks have more than one mesh in the length coordinate
    assert 384*Q(1,10000)/13**2>V
    assert (1-13*V)**2+Q(1,10)>1
    assert 321*Q(1,19)**2<1
    assert 4*385*(1+Q(1,4*73))*Q(9,10)**385/(1-Q(9,10)**385)**2<Q(1,10**5)
    assert Q(386,385)*Q(9,10)<1
    constants(Q(1201,100),Q(12012,1000),80)
    print("PASS short / saddle constants",flush=True)
def main():
    sides()
    limit()
    with TemporaryDirectory() as d:
        exe=Path(d)/("witness.exe" if os.name=="nt" else "witness")
        compile_local(exe)
        finite(exe)
        for target in ("single_circle","single_saddle"):
            flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
            if os.name=="nt":flags.append("-Wl,--stack,33554432")
            run(flags+[str(Path(__file__).with_name(target+".cpp")),"-o",str(exe)],check=True)
            run([str(exe)],check=True)
    print("PASS K>=124, lambda in [73,200]")
if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main()
