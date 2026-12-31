"""Two independent checks of the rectangular batch theorem.
Call 'python rectangle.py 2 5 2' with f, sequential cost a and rounds p.
With no arguments, check arithmetic and solve small *purchase* games.
"""
from functools import cache,lru_cache
from itertools import combinations
from pathlib import Path
from math import comb
import csv,sys

OUT=Path(__file__).resolve().parent/'结果'

@cache
def plan(k,s,p):
    """Return (canonical conditional budget, smallest reserve)."""
    if not k*s:return 0,0
    if p==1:return comb(k+s,k)-1,0
    if p>k+s-1:return plan(k,s,k+s-1)
    candidates={plan(i,h,p-1)[0] for i in range(1,k+1) for h in range(s+1)}
    def heavy(q):
        total=0
        for i in range(1,k+1):
            m=max(h for h in range(s+1) if plan(i,h,p-1)[0]<=q)
            total+=comb(s-m+k-i,k-i+1)
        return total
    return min((q+heavy(q),q) for q in candidates)

def arithmetic():
    from cover import threshold
    from universal import plan as D
    rows=[]
    for p in range(1,9):
        for k in range(1,11):
            for s in range(1,13):
                v,q=plan(k,s,p)
                assert v==plan(s,k,p)[0]
                assert k+s-1<=v<=comb(k+s,k)-1
                if s>=k+2:assert v<=plan(k+1,s-1,p)[0]
                assert D(k,s,p)[0]<=v<=D(k,s+k-1,p)[0]
                if k==2 or s==2:assert v==threshold(k+s-1,p)
                if p>=k+s-1:assert v==k+s-1
                if p>=2:
                    @cache
                    def direct(i,h,q):
                        if not i*h or plan(i,h,p-1)[0]<=q:return 0
                        return 1+direct(i-1,h,q)+direct(i,h-1,q)
                    assert (v,q)==min((r+direct(k,s,r),r) for r in range(v+1))
                    direct.cache_clear()
                rows.append((k-1,k+s-1,p,v,v-q,q))
    return rows

def tree(k,s):
    # Each demand is represented by its two disjoint masks of possible payers.
    # Branches are numbered after private probes, allocated during a DFS.
    ones=[];zeros=[]
    nxt=comb(k+s-1,k)
    def build(pos,neg,i,j):
        nonlocal nxt
        if j==0:return
        if i==1:
            for _ in range(j):
                ones.append(pos | 1<<len(ones));zeros.append(neg)
            return
        t=nxt;nxt+=1
        build(pos,neg|1<<t,i,j-1)
        build(pos|1<<t,neg,i-1,j)
    build(0,0,k,s)
    assert nxt==comb(k+s,k)-1
    assert len(ones)==comb(k+s-1,k)
    assert all(a.bit_count()==k and not a&b for a,b in zip(ones,zeros))
    return nxt,ones,zeros

def subsets(pool,must,size):
    v=pool&~must;bits=[]
    while v:
        x=v&-v;bits.append(x);v-=x
    for S in combinations(bits,size-must.bit_count()):
        yield sum(S)+must

def exact(k,s,p):
    # Does not read plan(). General minimax search, including early private
    # purchases and failed probes anywhere in a batch. Start from published
    # sequential lower bound a (Yoo, Zenodo 24983454, Theorem 1).
    n,O,Z=tree(k,s)
    B=(1<<n)-1
    @lru_cache(maxsize=80000)
    def play(Q,R,p,cap):
        known=Q^R;left=k-1-R.bit_count()
        need={a&~Q for a,z in zip(O,Z) if not (a&known or z&R)}
        if not need:return True
        if not p or cap<=left or min(map(int.bit_count,need))<=left:return False
        if p==1:
            # One fixed batch works iff >left purchased success sources per
            # remaining demand. To defeat a smaller set, fail just its success
            # sources (no rejection credit for that demand on those probes).
            force=union=0
            for a in need:
                union|=a
                if a.bit_count()==left+1:force|=a
            if force.bit_count()>cap:return False
            return any(all((a&c).bit_count()>left for a in need)
                       for c in subsets(union,force,min(cap,union.bit_count())))
        for size in range(1,min(cap,n-Q.bit_count())+1):
            for mask in subsets(B&~Q,0,size):
                if all(play(Q|mask,R|f,p-1,cap-size)
                       for j in range(min(left,size)+1) for f in subsets(mask,0,j)):
                    return True
        return False
    val=next(v for v in range(k+s-1,n+1) if play(0,0,p,v))
    calls=play.cache_info().misses
    play.cache_clear()
    return n,val,calls

def run():
    if len(sys.argv)>1:
        f,a,p=map(int,sys.argv[1:])
        if not a>f>=0 or p<=0:raise ValueError("Require a>f>=0, p>=1")
        v,q=plan(f+1,a-f,p)
        print(f'f={f}, a={a}, p={p}: C={v}, first={v-q}, reserve={q}')
        return
    OUT.mkdir(exist_ok=True)
    rows=arithmetic()
    with (OUT/'rectangle.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['f','a','p','C','first','reserve']);w.writerows(rows)
    print(len(rows),'rectangle entries checked',flush=True)
    rows=[]
    for k,s in [(2,2),(2,3),(2,4),(3,2),(3,3),(4,2),(4,1),(5,1)]:
        for p in range(1,4):
            n,v,calls=exact(k,s,p)
            assert plan(k,s,p)[0]==v,(k,s,p,v)
            rows.append((k-1,k+s-1,p,n,v,calls))
            print('exact',rows[-1],flush=True)
    with (OUT/'rectangle_search.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['f','a','p','probes','cost','states_explored']);w.writerows(rows)
if __name__=='__main__':run()
