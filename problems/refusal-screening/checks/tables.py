"""Independent fast exact envelope using cutoff binomials and monotone minimizers.
Usage: python tables.py 3 8 2
No third-party packages. Use without arguments for the cross-checks.
"""
from pathlib import Path
from bisect import bisect_right
from math import comb,factorial
from fractions import Fraction
import sys,csv
OUT=Path(__file__).resolve().parent/'结果'
def tables(K,N,P):
    assert K>=1 and N>=1 and P>=1
    prev=[[0]*(N+1)]+[[sum(comb(h,i) for i in range(1,k+1)) for h in range(N+1)] for k in range(1,K+1)]
    yield prev, [[0]*(N+1) for _ in range(K+1)]
    for j in range(2,P+1):
        new=[[0]*(N+1) for i in range(K+1)]
        cap=[[0]*(N+1) for i in range(K+1)]
        cols=set()
        for k in range(1,K+1):
            cols.update(prev[k])
            Q=sorted(cols)
            lim=[None]+[[bisect_right(row,q)-1 for q in Q] for row in prev[1:k+1]]
            def fill(low,high,first,last):
                if low>high:return
                h=(low+high)//2
                best=None;arg=-1
                for col in range(first,last+1):
                    val=Q[col]
                    if best is not None and val>=best:break
                    for i in range(k):
                        x=h-lim[k-i][col]
                        if x>i:val+=comb(x,i+1)
                    if best is None or val<best:best=val;arg=col
                new[k][h]=best;cap[k][h]=Q[arg]
                fill(low,h-1,first,arg)
                fill(h+1,high,arg,last)
            fill(1,N,0,len(Q)-1)
            assert all(v>=i for i,v in enumerate(new[k]))
            assert new[k]==sorted(new[k]) and cap[k]==sorted(cap[k])
        prev=new
        yield new,cap

def check():
    from universal import plan
    total=0
    for p,(table,qs) in enumerate(tables(12,16,16),1):
        for r in range(1,13):
            for h in range(1,17):
                got=(table[r][h],qs[r][h])
                target=plan(r,h,p)
                assert got==target,(r,h,p,got,target)
                total+=1
    # Identities for the second coefficient independent of d after scaling
    g=lambda p,l:Fraction(p*(p-l),l*(l+1))
    for p in range(2,101):
        assert g(p,p)==0 and g(p,1)==g(p-1,1)+p-1
        for l in range(2,p):
            assert (p-1)*g(p,l)==(p-l)*g(p-1,l)+(l-1)*g(p-1,l-1)
    print('independent table cells',total,flush=True)
    rows=[]
    for p,(table,qs) in enumerate(tables(6,32768,4),1):
        print('large pass',p,flush=True)
        if p==1:continue
        for r in range(2,7):
            d=(r+p-1)//p;ell=d*p-r+1
            for h in [16,64,256,1024,4096,16384,32768]:
                val=table[r][h];m=Fraction(h,ell)
                # Exact rational normalized difference. Do not compare rounded floats.
                diff=p*m**d-factorial(d)*val
                scaled=diff**(d+1)/m**(d*(d+1)-1)
                limit=(d*g(p,ell))**(d+1)*(d+1)
                rows.append((r,h,p,val,qs[r][h],d,ell,str(diff),str(scaled),str(limit)))
    OUT.mkdir(exist_ok=True)
    with (OUT/'scaling.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('r b p D residual d ell leading_minus_factorial_D normalized_power predicted_limit'.split());w.writerows(rows)
def report(k,n,p):
    if k<1 or n<0 or p<1:raise ValueError("Use r>=1, b>=0, p>=1.")
    if n==0:return print("B_p = 0")
    if p>=n or k==1:return print("B_p =",n)
    k=min(k,n)
    for j,(d,qs) in enumerate(tables(k,n,p),1):
        q=qs[k][n];print(f'p={j}: exact worst B_p={d[k][n]}, first batch={d[k][n]-q}, reserved={q}')
        if j==p:
            for i in range(k):
                L=bisect_right(last[k-i],q)-1 if j>1 else 0
                if comb(n-L,i+1):
                    print(f'  {i} prior negatives: query reachable nodes at depths {i} through {n-L-1}')
        last=d
if __name__=="__main__":
    if len(sys.argv)==1:check()
    else:report(*map(int,sys.argv[1:]))
