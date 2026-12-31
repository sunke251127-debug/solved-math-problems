"""Direct test of the finite one-failure covering formula.
The instance is Yoo (Zenodo 24983454), section 3, specialized to f=1.
Here a rejection of branch i covers all groups strictly after i.
Probes sometimes termed private are NOT constrained to come later.
"""
from itertools import combinations
from functools import cache
from math import isqrt,comb
from pathlib import Path
import csv
OUT=Path(__file__).resolve().parent/'结果'
def threshold(a,p):
    for t in range(comb(a,2)):
        if a<=(p-1)*(t+1)+(1+isqrt(1+8*(t+1)))//2:return a+t
    raise ArithmeticError
def explicit(a):
    masks=[];overall=0;start=0
    for j in range(1,a):
        z=((1<<(a-j))-1)<<start
        masks.append(z);overall|=z;start+=a-j
    # Assign rejection credit to precisely the subsequent groups.
    gains=[(x,sum(masks[i+1:])) for i,x in enumerate(masks)]
    gains.extend((1<<j,0) for j in range(start))
    n=len(gains)
    @cache
    def outcomes(paid):
        pos=0
        for j in range(n):
            if paid>>j&1:pos|=gains[j][0]
        return pos
    @cache
    def after(paid,j):
        # With the unique failure known, remaining successes must be bought.
        yes=outcomes(paid^(1<<j))|gains[j][1]
        if yes==overall:return 0
        need=overall^yes
        cand=tuple(i for i in range(n) if not(paid>>i&1) and gains[i][0]&need)
        for c in range(1,len(cand)+1):
            for q in combinations(cand,c):
                active=yes
                for i in q:active|=gains[i][0]
                if active==overall:return c
        raise AssertionError
    @cache
    def viable(paid,b,p):
        if outcomes(paid)==overall:return True
        if b==0 or p==0:return False
        rest=tuple(i for i in range(n) if not (paid>>i&1))
        for size in (range(1,min(len(rest),b)+1) if p>1 else [min(len(rest),b)]):
            for q in combinations(rest,size):
                total=paid|sum(1<<j for j in q)
                if p==1 and outcomes(total)!=overall:continue
                if all(after(total,j)<=(b-size if p>1 else 0) for j in q) and viable(total,b-size,p-1):
                    return True
        return False
    sol=[next(b for b in range(n+1) if viable(0,b,p)) for p in range(1,a+1)]
    outcomes.cache_clear();after.cache_clear();viable.cache_clear()
    return n,sol
def run():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for a in range(2,6):
        n,sol=explicit(a)
        expected=[threshold(a,p) for p in range(1,a+1)]
        print('cover',a,n,sol,flush=True)
        assert sol==expected and sol[0]==n and sol[-1]==a
        rows.append((a,n,' '.join(map(str,sol))))
    with (OUT/'cover.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['a','probes','exact_C1_to_Ca']);w.writerows(rows)
if __name__=="__main__":run()
