"""Joint large-p, large-k two-parameter coefficients by interval differentiation."""
import density_limit as dl
from density_limit import I,J,Q,O,H,L,V,W

def dh(f):
    return J({(i-1,j,k):i*q for (i,j,k),q in f.c.items() if i})

def shifted():
    h0,z0,*_=dl.contact()
    dl.D=4
    f,m,w,e=dl.profile(h0,z0)
    h=J(h0,H); v=J(0,V)
    x=1-h*v
    R=sum((h**(i+1)*v**i/(i+1) for i in range(dl.D+1)),J(0)).expminus()
    root=x*(1-R)/h*(1+1/e)/2
    amp=x/h*(root+v)*(1+e)/2
    Y=m**2/w
    def D(q):return -x*dh(q)
    def op(q):return m*x*dh(q)/w
    assert (D(m)-w)[O].l<=0<=(D(m)-w)[O].h
    K3=D(w);K4=D(K3)
    J1=-D(D(amp))/(2*amp*w)+K3*D(amp)/(2*amp*w**2)+K4/(8*w**2)-5*K3**2/(24*w**3)
    del_l=op(amp)/amp-(op(w)/w-op(m)/m)/2
    L1=op(del_l)-del_l
    c=Y-Y**2/2-L1
    q=J1-Y/12
    r=op(q)-q
    E=(Y-1)*L1-Y**2/2+Y**3/6-(op(r)-2*r)
    H2=Y[2,0,0]
    a=-Y[V]/Y[L]
    h1=-(Y[1,0,1]+Y[1,1,0]*a)/(2*H2)
    a2=-(Y[0,0,2]+a*Y[0,1,1]+a**2*Y[0,2,0]-h1**2*H2)/Y[L]
    T=(c[O]+1)/Y[L]
    T1=(c[V]+c[H]*h1+c[L]*a-T*(Y[0,1,1]+Y[1,1,0]*h1+2*Y[0,2,0]*a))/Y[L]
    u=(Y[1,1,0]*T-c[H])/(2*H2)
    b=-(E[O]-2-T*c[L]+T**2*Y[0,2,0]-H2*u**2)/Y[L]
    k=T/a
    offset=(k*T1-b-k**2*a2)/T
    corr_p=m[V]+m[L]*a+m[H]*h1
    corr_k=m[H]*u-m[L]*T
    y_fixed_p=m[V]-m[H]*Y[1,0,1]/(2*H2)
    y_fixed_k=-m[H]*c[H]/(2*H2)
    for name,val in [("C_I",c[O]),("E_I",E[O]),("A",a),("A2",a2),("T",T),("T1",T1),
                     ("b",b),("k/P",k),("last-column offset",offset),
                     ("n/k shift (onset)",corr_p),("n/p shift (onset)",corr_k),
                     ("n/k shift (fixed)",y_fixed_p),("n/p shift (fixed)",y_fixed_k)]:
        val.check(name,17)
    exact=-(f[2,0,0]/(w[O]*h0**2)+2*e[2,0,0]/(1+e[O])-(e[H]/(1+e[O]))**2)/w[O]
    assert (c[O]-exact).l<=0<=(c[O]-exact).h
    assert (corr_p*k+corr_k-y_fixed_p*k-y_fixed_k).l<=0<=(corr_p*k+corr_k-y_fixed_p*k-y_fixed_k).h
    dl.D=2

if __name__=="__main__":shifted()
