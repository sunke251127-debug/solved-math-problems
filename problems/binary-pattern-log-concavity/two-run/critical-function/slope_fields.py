"""Modular projection of the two continuous contacts. Optional python-flint."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from sys import argv
from math import isqrt
from array import array
import os
import edge_modular as e
from flint import nmod_poly

def setup(p,k):
    assert p>500 and not any(p%j==0 for j in range(2,isqrt(p)+1))
    e.P=p;e.K=k;e.setup()
    assert not any(e.special())
    assert len(e.A)==1+k//2 and len(e.R)==k+2 and len(e.S)==k+1

def compile_at(p,d):
    dst=Path(d)/("proj.exe" if os.name=="nt" else "proj")
    src=Path(__file__).with_name("slope_resultant.cpp")
    cmd=["g++","-std=c++17","-O3","-march=native","-fopenmp","-DPRIME="+str(p),str(src),"-o",str(dst)]
    run(cmd,check=True)
    return dst

def projection(p,k,file,exe,jobs):
    setup(p,k)
    data=str(k)+"\n"+" ".join(str(c) for q in [*sum(e.rows,[]),e.A,e.R,e.S] for c in q)
    run([str(exe),str(file),str(jobs)],input=data.encode("ascii"),check=True)
    return load(p,k,file,True)

def load(p,k,file,validate=False):
    a=array("I")
    with Path(file).open("rb") as f:a.fromfile(f,1<<19)
    assert a.itemsize==4
    def pol(coeff):return nmod_poly(list(coeff),p)
    f,b=(pol(a[i:i+(1<<18)]) for i in (0,1<<18))
    d=2*k+1
    n=(4*d-2)*(k+49)-2*48**2
    print("expected",n,d*k//2,"actual",f.degree(),b.degree(),flush=True)
    assert f.degree()==n and b.degree()==d*k//2
    assert b(24) and b.gcd(b.derivative()).degree()==0
    if validate:
        # Evaluate several points away from the Fourier grid directly.
        # The top coefficient of S vanishes at 24, so pad its formal degree.
        assert e.K==k and e.P==p
        for t in (0,1,24,25,37,654321%p,p-3):
            a0,a1,a2=[[e.ev(c,t) for c in r] for r in e.rows]
            b0,b1,b2=[[e.ev(e.derivative(c),t) for c in r] for r in e.rows]
            main=pol(e.res(a0,a1,a2))
            du=pol(e.grad(a0,a1,a2,b0,b1,b2))
            mass=pol(e.A); mid=pol(a1)
            if t==24:
                assert main.degree()<k+49 and du.degree()<k+49 and f(t)==0
            else:
                assert main.degree()==du.degree()==k+49
                assert main.resultant(du)==f(t)
            assert mid and mass.resultant(mid)*mass.leading_coefficient()**(24-mid.degree())==b(t)
        print("PASS direct Sylvester checks at seven points",k,p,flush=True)
    x=pol([p-24,1])
    g,r=divmod(f,b*b*x**(5*(d-48)-4))
    assert not r
    print("remaining degree",g.degree(),"gcd derivative",g.gcd(g.derivative()).degree(),"value at 24",g(24),flush=True)
    assert g.gcd(g.derivative()).degree()==0 and g(24) and g(0)
    return g

if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    p=int(argv[1]);jobs=int(argv[2])
    Path("exploration").mkdir(exist_ok=True)
    with TemporaryDirectory() as tmp:
        exe=compile_at(p,tmp)
        for k in map(int,argv[3:] or [114,116]):
            file=Path("exploration")/("projection-%d-%d.bin"%(p,k))
            projection(p,k,file,exe,jobs)
