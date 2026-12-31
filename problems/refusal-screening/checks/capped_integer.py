"""Second certificate for the rank-three cap proof (above.tex).

All probability terms are rounded DOWN to 24 decimal places by integer
division. Scores are rounded UP. We try every possible leaf count in
the boundary rows. The other endpoint of each tie is given the largest
number of outside neighbours allowed by its incident-edge weight.
No import of the rational calculation or its list of exceptions.
"""
from collections import Counter

P=10**24


def ceil(a,b):
    return -((-a)//b)


def den(a):
    return a*(a-1)*(a-2)


def value(t,c):
    return t+1+c*t*(t+1)//2


def rival(H,d,R,not_leaf=False):
    assert R>=0
    # 2 times the competing degree divided by the sum of degrees.
    def charge(x):
        v=max(1+not_leaf,x+1)
        return (2*v*P)//((v+d)*den(H+x))
    if not_leaf and R>0:return min(charge(0),charge(1),charge(R))
    return min(charge(0),charge(R))


def coarse():
    failures=[]
    counts=Counter()
    for t in range(6,240):
        for c in range(2,min(19,(t-2)//2)+1):
            M=t+c
            A=value(t,c)
            for a in range(c):
                m=c-a
                h=t+a+1
                basic=2*P//(h*(h-1))
                excess=A*basic-m*P
                if excess>2*P:continue
                Z=4*P//den(h+M-1)
                for u in range(min(h,16)-1,0,-1):
                    if excess*u>2*P:continue
                    # Discharge the two deficits separately when possible.
                    v0=max(u,ceil(c*t,c+1)-u+1)
                    if v0>=h:continue
                    if (A*u*(h-1)*rival(h,u,M-1)>P and
                        A*u*(h-1)*Z>2*P):continue
                    for v in range(v0,h):
                        if u==v==t and m==c:continue
                        hurdle=ceil(P*(v+u),u*v)-excess
                        if hurdle<0:continue
                        if u==1:
                            p=rival(h,1,M-1-v,True)
                            lmin=max(1,c*(t-v))
                            if lmin>v:continue
                            # Split off just the higher ties. A simple leaf tie
                            # carries exactly 1/den(h) in the unscaled units.
                            counts['leaf candidates']+=v-lmin+1
                            q=min((l-1)*(P//den(h))+(v-l)*p+
                                    ((l-1)*(l-2)*P)//(den(h)*(h-l))
                                    for l in range(lmin,v+1))
                            low=q+(h-1-v)*Z
                        else:
                            xpay=rival(h,v,M-1-u)
                            ypay=rival(h,u,M-1-v)
                            seed=(u-1)*xpay+(v-1)*ypay+(h-u-v)*Z
                            slope=Z-xpay-ypay
                            low=seed+min(slope*max(0,u+v-h),slope*(u-1))
                        counts['endpoint pairs']+=1
                        if A*low<=hurdle:
                            failures.append((t,c,m,u,v))
    print('Outward rounded coarse checks',dict(counts),'revisit',len(failures))
    return failures


def refine(row):
    t,c,m,u,v=row
    assert c==m==2 and 6<=t<=15
    h=t+1
    A=value(t,c)
    Z=4*P//den(h+t+1)
    goal=m*P+ceil(P,u)+ceil(P,v)
    verified=0
    def side(length,leaves,other,centre,ones):
        simple=(2*P)//((other+1)*den(h))
        weak=rival(h,other,t+1-centre,True)
        strong=rival(h,other,t-centre,True)
        a=min(ones,length-leaves)
        return leaves*simple+a*weak+(length-leaves-a)*strong
    for common in range(max(0,u+v-h),u):
        x=u-common-1
        y=v-common-1
        z=h-u-v+common
        base=2*P//(h*(h-1))+z*Z
        for i in range(x+1):
            for j in range(y+1):
                multi=(P*j*(j-1))//((h-1-j)*den(h)) if u==1 else 0
                for lost in range(i+j,i+j+common+1):
                    # A deleted triangle or disjoint leaf edges consume two
                    # points of every surviving witness.
                    if lost>i+j or (i and j):after=value(t-2,c)
                    else:after=value(t-1,c)-(lost>0)
                    cap=after+2+lost+2*(u+v-1)-A
                    if cap<0:continue
                    for a in range(min(u-1,cap)+1):
                        for b in range(min(v-1,cap-a)+1):
                            low=base+multi+side(x,i,v,u,a)+side(y,j,u,v,b)
                            assert low*A>goal,(row,common,i,j,lost,a,b)
                            verified+=1
    return verified


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    rows=coarse()
    assert len(rows)==23
    print('Weight, leaf and actual isolation combinations',sum(map(refine,rows)))
    print('Integer cap certificate passed')


if __name__=='__main__':main()
