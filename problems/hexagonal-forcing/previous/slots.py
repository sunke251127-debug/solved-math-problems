"""Verify the finite local cases in the strengthened lower bound (Appendix A).
No graph packages. Check all 3**6 ring words and independently generate all
possible leaf attachments when the three remaining cells form a connected set.
"""
from collections import Counter
from itertools import combinations, product

D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def step(p,i):
    dx,dy=D[i%6]
    return (p[0]+dx,p[1]+dy)
def near(x,y):
    return (x[0]-y[0],x[1]-y[1]) in D
def require(ok,details):
    if not ok:raise AssertionError(details)

def scores():
    maximum={}
    words=0
    for ring in product('.NL',repeat=6):
        words+=1
        d=ring.count('N')
        nbs=[(ring[i-1],ring[(i+1)%6]) for i,x in enumerate(ring) if x=='L']
        if any('.' not in pair for pair in nbs):continue
        # This is twice the assigned weight at the central face.
        value=sum(1 if 'N' in t else 2 for t in nbs)
        key='2a' if d==2 and any(ring[i]==ring[i-1]=='N' for i in range(6)) else str(d)
        maximum[key]=max(value,maximum.get(key,0))
        if d:require(value<=6-d,ring)
    require(maximum=={'0':8,'1':5,'2a':4,'2':2,'3':2,'4':1,'5':0,'6':0},maximum)
    print("Ring check:",words,"words, maxima of twice the charge:",dict(sorted(maximum.items())))


def placements(T):
    # When three non-leaf cells remain, each of six distinct leaf faces must
    # be adjacent to one or two of them. Each has one of two possible ordered
    # sides if there is just one neighbour, or one forced pair if there are two.
    candidates=sorted({step(c,i) for c in T for i in range(6)}-T)
    for leaf in combinations(candidates,6):
        chosen=T|set(leaf)
        slots=[]
        for c in leaf:
            occupied={i for i in range(6) if step(c,i) in chosen}
            opts=[i for i in range(6) if occupied<={i,(i+1)%6}]
            if not opts:break
            slots.append(opts)
        if len(slots)<6:continue
        for sides in product(*slots):
            caps=[{step(c,i+3),step(c,i+4)} for c,i in zip(leaf,sides)]
            yield leaf,caps

def check_neutral(T):
    stats=Counter()
    for leaf,caps in placements(T):
        stats['candidates']+=1
        chosen=T|set(leaf)
        union=set().union(*caps)
        if len(union)!=12 or union&chosen:
            stats['overlap']+=1
            continue
        if any(near(u,v) for A,B in combinations(caps,2) for u in A for v in B):
            stats['adjacent_caps']+=1
            continue
        if any(near(u,v) for c,A in zip(leaf,caps) for u in A for v in chosen-{c}):
            stats['unwanted_contact']+=1
            continue
        stats['survivors']+=1
    require(stats['survivors']==0 and stats['candidates']>0,stats)
    return dict(stats)


def main():
    scores()
    for name,T in [('triangle',{(0,0),(1,0),(0,1)}),('straight',{(0,0),(1,0),(2,0)}),
                   ('turn',{(0,0),(1,0),(-1,1)})]:
        print(name,check_neutral(T))
    print('Local obstructions PASS')

if __name__=='__main__':main()
