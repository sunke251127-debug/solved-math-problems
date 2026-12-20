"""Proof of the analytic remainder, including the complex-parameter outer arc."""
from fractions import Fraction as Q
from math import factorial
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import os
from frontier_tails import expneg
def constants():
    A=Q(8,5);R=Q(17,64);b=Q(1,4);n=22;k=384
    t=Q(1145,100);T=Q(1255,100);z=Q(583,8)
    dt=Q(1,2048);dl=Q(1,128)
    assert 2*Q(69,100)**115/(115*(1-Q(69,100)**2))<Q(1,10**17)
    assert 2*Q(334,1000)**43/(43*(1-Q(334,1000)**2))<Q(1,10**17)
    assert expneg(t-dt)<Q(11,10**6)
    # t^2 exp(-t)/(1-exp(-t))^2 decreases
    beta=4*z*t*t*expneg(t)/(1-expneg(t))**2
    assert beta<Q(42,100)
    assert Q(9,10)**2*(1+beta)<Q(11,10)**2
    # all changes below scale with w=1/(1+|y|)<=1
    h=Q(11,10**6)
    relU=dt/(1-dt)*h/(1-h)
    assert relU<Q(1,10**7)
    rel=(1+dl/70)*(1+dt/t)**2/(1-dt)/(1-relU)**2-1
    assert rel<Q(1,1000)
    eta=beta*rel
    assert eta<Q(42,100000)
    # sqrt(1+beta) has real part >=1 throughout.
    de=eta/2
    assert (1-relU)*(1-de/2)/(1+dt/t)>Q(99,100)
    assert 1/(1+beta)>Q(7,10)
    dAlpha=T*h/(1-h)*((1+dt/t)/(1-dt)/(1-relU)-1)
    assert dAlpha<Q(1,10**6)
    assert de*(T/2+1)+dAlpha+dt<Q(3,1000)
    assert (1+h)**2<Q(895,1000)**2*(1-h)**2*(1-dt/t)**2*Q(5,4)
    assert (1+dl/70)/(1-dt)<Q(1001,1000)
    assert Q(895,1000)*Q(94,100)*Q(9,10)+Q(1001,1000)*Q(1,10)<Q(94,100)**2
    assert Q(94,99)/(1-Q(3,1000))**2<Q(96,100)
    assert Q(893,1000)/(1-Q(3,2000))<Q(895,1000)
    # Divide by sqrt(pi) only where it cancels Gaussian moments.
    e1=16*Q(factorial(2*n),4**n*factorial(n))/(k*A*R*R)**n/(1-(b/R)**2)
    e2=16*expneg(k*A*b*b)*sum((b/R)**(2*i)/(b*19*(A-i/(k*b*b))) for i in range(n))
    e3=32*20*b*2*Q(895,1000)**k
    e4=16*20*b*2*Q(1,2)**k
    e5=4*20*4*Q(96,100)**(k-1)*Q(4,5)**((k-5)//2)/(k-5)
    assert (n+1)<k*A*b*b
    assert (1+Q(1,k))**(n+1)*Q(895,1000)<1
    assert (1+Q(1,k))**(n+1)*Q(96,100)**1*Q(895,1000)<1
    print("upper units 1e-18",*[1+int(v*10**18) for v in (e1,e2,e3,e4,e5)],flush=True)
    assert e1+e2+e3+e4+e5<Q(3,10**14)
    print("PASS error 3e-14*(384/k)^22 before parameter derivative costs",flush=True)
def circle():
    with TemporaryDirectory() as d:
        exe=Path(d)/("circle.exe" if os.name=="nt" else "circle")
        run(["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off",
             str(Path(__file__).with_name("frontier_circle.cpp")),"-o",str(exe)],check=True)
        run([str(exe),"0","32"],check=True)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    constants()
    circle()
