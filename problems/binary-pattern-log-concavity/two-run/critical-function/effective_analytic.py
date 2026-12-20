"""Proof of the analytic remainder, finite lattice with moving endpoints."""
from fractions import Fraction as Q
from math import factorial
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import os
from frontier_tails import expneg
def constants(t=Q(1145,100),T=Q(1255,100),z=Q(73)):
    A=Q(8,5);R=Q(17,64);b=Q(1,4);n=22;k=384
    assert Q(1145,100)<=t<T<=Q(1255,100) and 73<=z<=80
    dt=Q(1,2048);dl=Q(1,128)
    assert 2*Q(69,100)**115/(115*(1-Q(69,100)**2))<Q(1,10**17)
    assert 2*Q(334,1000)**43/(43*(1-Q(334,1000)**2))<Q(1,10**17)
    assert expneg(t-dt)<Q(11,10**6)
    # F(x)=int_0^1 exp(ux)du. On |s|<=1/2 at real/complex parameters and in the tail.
    dv=Q(1,524288);dy=Q(1,65536)
    v=Q(1,381288)
    assert (T+dt)*(v+dv)*Q(3,2)<Q(1,10**4)
    assert Q(1,10**12)/(24*(1-Q(1,10**4)))<Q(1,10**12)
    assert dt+(T+dt)*dy<Q(7,10000)
    darg=(T+dt)*dv+dt*v+(T+dt)*(v+dv)*dy
    assert darg<Q(26,10**6) and T*v+darg<Q(1,10**4)
    assert 1/(2*(1-T*v-darg))<Q(501,1000)
    dF=Q(3,10**5)
    assert Q(501,1000)*darg*Q(11,7)<dF
    assert (1+dF)/(1-dF)/(1-dy)<Q(1001,1000)
    # bounds for lattice L at the real parameters
    c=Q(99998,100000)
    assert (1-(T*v)**2)*(1-(5*T*v)**2/6)**2>c
    assert 4*(1-(T*v)**2)>Q(2,5)*Q(22,7)**2
    # t^2 exp(-t)/(1-exp(-t))^2 decreases
    beta=4*z*t*t*expneg(t)/(1-expneg(t))**2/(1-T*v)**2
    assert beta<Q(42,100)
    assert Q(9,10)**2*(1+beta)<Q(11,10)**2
    # all changes below scale with w=1/(1+|y|)<=1
    h=Q(11,10**6)
    relU=dt/(1-dt)*h/(1-h)
    assert relU<Q(1,10**7)
    rel=(1+dl/70)*(1+dt/t)**2*(1+dF)**2/(1-dt)/(1-relU)**2-1
    assert rel<Q(1,1000)
    eta=beta*rel
    assert eta<Q(42,100000)
    # sqrt(1+beta) has real part >=1 throughout.
    de=eta/2
    assert (1-relU)*(1-de/2)/(1+dt/t)/(1+dF)>Q(99,100)
    assert 1/(1+beta)>Q(7,10)
    dAlpha=T*h/(1-h)*((1+dt/t)/(1-dt)/(1-relU)-1)
    assert dAlpha<Q(1,10**6)
    dG=darg+dF/(1-dF)
    assert de*(T/2+2)+dAlpha+dt+2*dG<Q(3,1000)
    assert (1+h)**2<Q(896,1000)**2*(1-h)**2*(1-dt/t)**2*(1-dF)**2*(1-dy)**2*(1+c/4)
    assert (1+dl/70)/(1-Q(7,10000))<Q(1001,1000)
    assert Q(896,1000)*Q(94,100)*Q(9,10)+Q(1001,1000)*Q(1,10)<Q(94,100)**2
    assert (v+dv)*T/((1-T*v)*(1-h))<Q(1,10000)
    assert Q(94,99)*Q(1001,1000)/(1-Q(3,1000)-4*dy)**2<Q(96,100)
    # base amplitude >1/2 even after perturbing the epsilon term
    assert ((1+Q(4,5)-de)/2)*(1-Q(1,9000))>Q(1,2)
    assert Q(1001,1000)**2*(1+Q(1,9000))*2<3
    assert (1+Q(1,250))/(1-Q(1,250))<Q(101,100)
    assert (Q(1,2)+Q(1,250))/(1-Q(1,250))<Q(51,100)
    assert Q(893,1000)/(1-Q(3,2000))<Q(895,1000)
    # Divide by sqrt(pi) only where it cancels Gaussian moments.
    e1=16*Q(factorial(2*n),4**n*factorial(n))/(k*A*R*R)**n/(1-(b/R)**2)
    e2=16*expneg(k*A*b*b)*sum((b/R)**(2*i)/(b*19*(A-i/(k*b*b))) for i in range(n))
    e3=32*20*b*2*Q(895,1000)**k
    e4=16*20*Q(1,2)**k
    # Moving limits Y=pi/(tv)>10. Y_t,Y_tt<=Y, Y_v<=5Y^2.
    assert 3/(T*v)>10 and T/3<5
    assert 6*(4/dt+1/dy+1)*dt**2/2<1
    assert (1+c/4)*Q(895,1000)**2>1
    e5=160*20*Q(96,100)**(k-1)*((1+c/4)**(-((k-5)//2))+Q(41)**(-((k-5)//2)))/(k-5)
    e6=200*20*Q(96,100)**(k-1)*Q(41)**(-((k-3)//2))
    assert (n+1)<k*A*b*b
    assert (1+Q(1,k))**(n+1)*Q(895,1000)<1
    assert (1+Q(1,k))**(n+1)*Q(96,100)**1*Q(895,1000)<1
    print("upper units 1e-18",*[1+int(v*10**18) for v in (e1,e2,e3,e4,e5,e6)],flush=True)
    assert e1+e2+e3+e4+e5+e6<Q(3,10**14)
    print("PASS error 3e-14*(384/k)^22 before parameter derivative costs",flush=True)
def circle():
    with TemporaryDirectory() as d:
        exe=Path(d)/("circle.exe" if os.name=="nt" else "circle")
        run(["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off",
             str(Path(__file__).with_name("effective_circle.cpp")),"-o",str(exe)],check=True)
        run([str(exe),"0","32"],check=True)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    constants()
    circle()
