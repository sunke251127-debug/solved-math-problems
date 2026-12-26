"""Rational backward sums at mode four, short strings and rx <= 2."""
from fractions import Fraction as Q


def excess(v, factors):
    # Upper bound on (prod (1+i v)/(1+j v) - 1)/v for v from zero to the given bound.
    z=Q(0)
    for i,j in factors:
        assert 1+i*v>0 and 1+j*v>0
        z=max(z+i-j, ((1+i*v)*z+i-j)/(1+j*v))
    return z


def chart(t,T,c,l):
    v=min(Q(1,23),1/(192*t)) if t else Q(1,23)
    w=min(Q(1,192),T*v)
    alpha,Alpha=t/(1-2*t),T/(1-2*T)
    beta,Beta=t/(1-t),T/(1-T)
    g=-200*16**2
    for u in reversed(range(16)):
        L=2*u+l
        if L<0:
            continue
        A=excess(v,[(-u,0)]+[((u-c+j)*Beta,(2*u-c+j)*alpha) for j in (1,2)]
                       +[(0,(2*u-c+3)*alpha)])
        B=excess(v,[(0,1-u)]+[(max(i*alpha,i*Alpha),min(j*beta,j*Beta))
                for i,j in ((2*u-c,u-c),(2*u-c-1,u-c-1),(2*u-c-2,0))])
        z=L*w*192/191
        H=L*T*192/191*(4+z*(6+z*(4+z)))
        loss=Q(".22") if not u else Q(".021")
        margin=-A-B-Q("1.01")*T-H*(loss+v*H)
        if g<0:
            a=1-2*T
            h=(16*(1-t+(u-c+1)*w)*(1+Q("5.05")*w/a)**2*
               (2-2*t+(2*u-c+L+5)*w)**2*(1+L*w)**2/
               ((2-Q("5.05")*v)*(1+a-w)))
            g=margin+g*h/((L+1)*(L+2))
        else:
            g=margin
    return g


def tail_constants():
    p=Q(".37")
    v=Q(1,23)
    w=Q(1,192)
    assert (1-2*p+Q("5.05")*w)**2<Q(3,35)
    assert 1+4/(1-Q(1,96))<Q("5.05")
    assert 16/(2-Q("5.05")*v)<9
    assert 1/(1-2*p)**3<57
    assert (1-Q(3,50))**3/(1+v)>Q(".78")
    assert 57*9*9*v/4<51
    assert 1+2*p/(1-2*p)<4 and 96*p/(1-2*p)<137
    assert (2*p+w)/(1-w)<Q(".75")
    assert 4*Q("1.75")**3*(2+Q(1,16))*p/(1-w)<18
    assert 64+(137+180)/Q(16)+Q(".4")/16**2<100
    assert 2+2*p+6*w<Q("2.78")
    assert 16*(1+w)*Q("2.78")**2*Q("1.75")**2/((2-Q("5.05")*v)*(2-2*p-w))<200
    assert 100+200*Q(17,16)**2*Q(200,32**2)<200
    print("PASS lower support, terminal term and backward tail starting at 16")


def main():
    tail_constants()
    for c in range(2):
        for l in range(-1+c,2):
            stack=[(Q(0),Q(".37"))]
            answer=Q(10)
            count=0
            while stack:
                t,T=stack.pop()
                z=chart(t,T,c,l)
                if z<=0:
                    assert T-t>Q(1,10**5), (t,T,c,l,float(z))
                    a=(t+T)/2
                    stack.extend(((t,a),(a,T)))
                else:
                    count+=1
                    answer=min(answer,z)
            print("PASS c",c,"offset",l,"intervals",count,"ppm",int(10**6*answer),flush=True)


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main()
