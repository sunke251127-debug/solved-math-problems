"""No return of the end-point inequalities on the whole right half-line."""
from edge_jet import *
from edge_exact import P
def density():
    h=Q(1201,100);e=Q(8923,10000)
    x=1-h/P
    m=10**24
    def down(x):return Q((x*m)//1,m)
    def up(x):return -down(-x)
    def pw(n):
        if not n:return Q(1),Q(1)
        a,b=pw(n//2)
        c=x if n%2 else 1
        return down(a*a*c),up(b*b*c)
    l,r=pw(P)
    assert 0<l<r<1
    ymin=l/(1-l)**2
    ymax=r/(1-r)**2
    a=1-h*l/(1-l)
    b=h/2-a
    assert b>0 and a>0
    M=1+e*a+(1-e)*h/2
    N=x+e*(x-h*h*ymax)+b*b*e*(1-e*e)
    lam=(1-e*e)*x*x/(4*e*e*h*h*ymin)
    assert M>0 and M*M-N<-Q(1,2000) and lam<Q(7295,100)
    print("PASS density at",P,"lambda < 72.95, deficit > 1/2000")

def right():
    k=114
    delta=10**11 # 1e-4, covers the nearest integer length
    assert delta*P>19*D
    a,b=70151,73000
    # radius 0.15. First box starts at 70.151.
    for l in range(a,b,300):
        f,m,err=jet(k,center(k)[0],(l+150)*D//1000,delta,150*D//1000)
        g=diff(f,1)
        lo=Q(-2*g[O]-norm(g)-err(1),m)
        print(l,l+300,"scaled slope below -1e-10 times",lo*10**10//1,flush=True)
        assert lo>0
    print("PASS extending all negative witnesses up to 73")
if __name__=='__main__':
    density()
    right()
