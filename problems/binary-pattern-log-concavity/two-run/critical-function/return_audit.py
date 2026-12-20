"""Separate checks of the long- and short-string computations.

Long strings: differentiate actual tiling polynomials, compare with the
first-order defect computed from the recurrence and the hyperbolic formula.
Short strings: extract actual integer coefficients and check the two
corrections in all four directions. No interval or asymptotic claim here.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb
from return_model import density, long, solve

def raw(p,z,n,k,direction):
    e=int(direction<=2)
    N=n-e
    r=k+int(direction==1)
    s=k+int(direction==4)
    value=0
    for g in range(min(r//2,N//p),-1,-1):
        c=0
        for a in range(e+1):
            q=r-a-2*g
            if q<0:
                continue
            h=q+s
            u=sum((-1)**t*comb(q,t)*comb(N-p*(g+t),h)
                  for t in range(min(q,(N-h)//p-g)+1))
            assert u>=0
            c+=comb(q+g,g)*u
        value=value*z+c
    return value

def coefficients(p,n,k,direction):
    e=int(direction<=2)
    N=n-e
    r=k+int(direction==1)
    s=k+int(direction==4)
    m=N//p
    assert m*2<r
    coeff=[0]*(m+1)
    for a in range(e+1):
        i=r-a
        for u in range(m+1):
            y=N-u*p
            h=i+s-2*u
            if y<h:
                break
            val=comb(i-u,u)*comb(y,h)
            for g in range(u,0,-1):
                coeff[g]+=val
                val=-val*(g*(i-g+1)*(y-h)*(y-h-1))//((u-g+1)*(i-g+1-u)*(h+1)*(h+2))
                h+=2
            coeff[0]+=val
    assert min(coeff)>=0
    return coeff

def fast_row(p,z,n,k,direction):
    coeff=coefficients(p,n,k,direction)
    y=0
    for c in reversed(coeff):
        y=y*z+c
    return y

def long_check():
    tests=0
    for p in (1,2,7,43,100,723):
        for z in (1,3,32,p*p,100*p*p,10000*p*p,10**14):
            # A_i=H_i(1), B_i=H_i'(1) with H_i the polynomial in length.
            # U_i is the first moment of the monomer count, not the length.
            A=[1,p]
            B=[0,p*(p+1)//2]
            U=[0,p]
            for r in range(2,82):
                B.append(p*B[-1]+p*(p+1)//2*A[-1]+z*(B[-2]+p*A[-2]))
                U.append(p*(U[-1]+A[-1])+z*U[-2])
                A.append(p*A[-1]+z*A[-2])
            for i in range(len(A)):
                assert 2*B[i]==i*p*A[i]+U[i]
            for r in range(3,80,2):
                mu=[F(U[i],A[i]) for i in (r-1,r,r+1)]
                T=mu[1]-(mu[0]+mu[2])/2
                J=(mu[2]-mu[0])/2
                assert T>0 and 0<J<2
                m=r+1
                d=p+1-m*T+J
                crit=p+2+sum(c*i*(i-1-x)/2 for c,i,x in zip((-1,2,-1),(m-1,m,m+1),mu))
                assert crit==d
                sig=(D(p)/(2*D(z).sqrt()))
                sig=(sig+(1+sig*sig).sqrt()).ln()
                L=D(4*m).ln()
                dlong,ref,ww,_=long(p,L,2*m*sig-L)
                exact_ref=F(m,m+1)*(1-m*F(z**r,A[r]**2))
                assert abs(dlong-D(d.numerator)/d.denominator)<D('1e-52')
                assert abs(ref-D(exact_ref.numerator)/exact_ref.denominator)<D('1e-50')
                assert abs(ww/z-1)<D('1e-52')
                for e,s in ((1,r-1),(1,r),(0,r),(0,r+1)):
                    def correction(i):
                        a=A[i]+e*A[i-1]
                        t=s+i-r
                        return F(t*(B[i]+e*B[i-1]),a)+F(t*(t-1),2)
                    actual=correction(r+1)+correction(r-1)-2*correction(r)
                    expected=p+1-s*T+J
                    assert actual>=expected>=d
                    assert (actual==expected)==(e==0)
                    tests+=1
    print("PASS exact first-order inequalities and independent numerical hyperbolic check",tests)

def literal_check():
    tests=0
    for p in (1,2,3):
        for n in range(1,11):
            for d in range(1,5):
                key="10" if d in (1,4) else "01"
                pat=("0"+"1"*(p+1)) if d in (1,3) else ("1"+"0"*(p+1))
                values=[0]*(2*n+1)
                for b in range(2**(n-1)):
                    w=format(2*b+1,f"0{n}b")
                    h=sum(w.startswith(pat,i) for i in range(n))
                    values[w.count(key)+h]+=11**h
                for k,u in enumerate(values):
                    assert raw(p,11,n,k,d)==u
                    tests+=1
    print("PASS literal word checks",tests)

def row_check():
    for p,r in ((55,6),(80,9),(225,15),(1100,31)):
        z=10**r
        t=(D(z)/(p*p)).ln()
        t,=solve(lambda t:[density(p,z,t)["Ht"]],[t+3*t.ln()],42)
        assert abs(density(p,z,t)["Ht"])<D("1e-40")
        for d in range(1,5):
            a=density(p,z,t,d,True)
            scale=a["Hyy"]/(2*p*p)
            assert a["Htt"]>0
            errors=[]
            for k in {55:(80,160,320),80:(80,160,320),225:(320,640,960),1100:(320,1280,3200)}[p]:
                center=(a["y"]*k+a["dy"])*p
                n=int(center.to_integral_value())
                x,y,w=(fast_row(p,z,n,k+i,d) for i in (-1,0,1))
                if k<=160:
                    assert y==raw(p,z,n,k,d)
                assert min(x,y,w)>0
                g=D((k+1)*(y*y-x*w))/(y*y)
                pred=a["E"]+scale*(n-center)**2
                err=k*k*(g-a["H"]-a["C"]/k)-pred
                errors.append(float(err))
            print("p z direction",p,z,d,"k^2 residuals",*(f"{u:.7g}" for u in errors),flush=True)
            assert abs(errors[-1])<0.2+0.25*abs(float(a["E"]))
            assert abs(errors[-1])<0.65*abs(errors[0])+0.04
    print("PASS direct finite row and density comparison in all directions")

if __name__=="__main__":
    with localcontext() as c:
        c.prec=75
        literal_check()
        long_check()
        row_check()
