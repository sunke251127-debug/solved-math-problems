"""Second exact certificate. Standalone. No Jensen, fractions, floating
point, or enumeration of the number of leaves. For each exclusive neighbour
we enumerate its number of outside neighbours. A dynamic program balances
a guaranteed permutation mass against the largest possible score lost on
deleting the two endpoints. All scores and probabilities use one integer unit.
"""
from math import comb,lcm
from functools import cache
from pathlib import Path
import csv
OUT=Path(__file__).resolve().parent/'结果'
def value(n):
    if n==3:return 4
    return max(j+(n-j)*comb(j,2) for j in range(2,n+1))

def check(n,eps=1,seeds=None):
    A=value(n)
    previous=value(n-1)
    target=A+eps
    unit=lcm(*(z*(z-1)*(z-2) for z in range(3,2*n+1)))
    K=[0,0,0]+[unit//(z*(z-1)*(z-2)) for z in range(3,2*n+1)]
    score=[0]+[unit//j for j in range(1,n)]
    # For n>=13 use maximum degree n-1 as a relaxation, with no counting of
    # high-degree edges. For n<=12 use each true possible upper degree.
    big=n>12
    count=0; skipped=0
    for R in ([n-1] if big else range(1,n)):
        row=[]
        for h in range(3,n+1):
            t=n-h
            base=unit//comb(h,2)
            z=K[h+R]
            # Direct maximization over degrees, without the endpoint formula.
            if big and 2*max(score[j]-target*z*(h-1-j)
                    for j in range(1,h-1+eps))+t*unit<target*base:
                # With eps=0 the endpoint j=h-1 pays exactly 1/(h-1).
                assert t*unit+2*score[h-1]<=target*base
                skipped+=1
                continue
            for u in range(1,min(h-1,R)+1):
                for v in range(u,min(h-1,R)+1):
                    if not eps and big and u==v==h-1:continue
                    gain=t*unit+score[u]+score[v]
                    if big and target*(base+z*(2*h-2-u-v))>gain:continue
                    left=min(n-1-u,t+v-1)
                    right=min(n-1-v,t+u-1)
                    needed=target-previous-2-t
                    if needed>(u-1)*(left+1)+(v-1)*(right+1):continue
                    best=2*unit
                    for c in range(max(0,u+v-h),u):
                        X=u-1-c
                        Y=v-1-c
                        start=base+4*z*(h-u-v+c)
                        rx=min(R-1,n-u-1);ry=min(R-1,n-v-1)
                        if big and target*(start+X*K[h+rx]+Y*K[h+ry])>gain:continue
                        required=needed-c*(left+right+1)
                        if X*(left+1)+Y*(right+1)<required:continue
                        # Friendly relaxation: all common neighbours can be
                        # isolated. Each exclusive neighbour of outside degree
                        # zero may be counted as a newly isolated point.
                        @cache
                        def cost(x,y,need):
                            if need>x*(left+1)+y*(right+1):return 2*unit
                            if not x and not y:return 0
                            if need<=0:return x*K[h+rx]+y*K[h+ry]
                            if x:
                                return min(K[h+r]+cost(x-1,y,need-min(left,n-u-1-r)-int(r==0))
                                       for r in range(rx+1))
                            return min(K[h+r]+cost(0,y-1,need-min(right,n-v-1-r)-int(r==0))
                                       for r in range(ry+1))
                        best=min(best,start+cost(X,Y,required))
                        cost.cache_clear()
                        count+=1
                    if best>unit:continue
                    if big:
                        if gain>=target*best:raise AssertionError((n,h,u,v,gain,best))
                    else:
                        row.append((gain,best,v,h,u))
        if big:continue
        # Let P/B be the largest score-to-mass ratio. No division.
        prominent=[p for p in row if p[2]==R]
        if not prominent:continue
        P,B=0,1
        for g,w,*_ in row:
            if g*B>P*w:P,B=g,w
        loss=min(P*w-g*B for g,w,*_ in prominent)
        assert loss>=0
        if (P-target*B)*unit>=R*loss:
            if eps:raise AssertionError(('degree',n,R,P,B,loss,unit))
            for g,w,v,h,u in row:
                if g>=target*w and u+v<2*h-2:seeds.append((n,R,h,u,v))
    return n,A,count,skipped

def run():
    OUT.mkdir(exist_ok=True)
    # For h=3,...,n the one-variable direct maximum can be cached by
    # convexity, but is deliberately evaluated by its definition here.
    rows=[check(n) for n in range(4,400)]
    with (OUT/'isp2_second.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['a','maximum','dp_checks','easy_sizes']);w.writerows(rows)
    print('independent integer proof',len(rows),'values',sum(z[2] for z in rows),'local dynamic programs')
if __name__=='__main__':run()
