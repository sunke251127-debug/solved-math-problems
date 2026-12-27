"""Independent local inequality audit. No dependency on least.py, state.py,
trees.py or the SCC solver when extracting the local states. Read the rim-based
shape catalogue and rebuild all rows directly on the original vertices.
"""
from independent import encode_graph,all_maximal_size,transpose,bits
from hexagons import maximum_matching,graph
from lattice import ROOT,dec,near,walk
from itertools import combinations,product
from functools import lru_cache
from collections import Counter,defaultdict
import argparse,json,gzip

scale_unit=352

def placements(S):
    for v in sorted(S):
        for a,b in combinations(sorted(near(v)&S),2):
            if near(a)&S=={v,b} and near(b)&S=={v,a}:yield a,b

def measured(S,q,distrib):
    vv,adj=encode_graph(S)
    mate=maximum_matching(graph(S))
    index={v:i for i,v in enumerate(vv)}
    assert len(mate)==len(vv)
    rows=all_maximal_size(adj,[index[mate[v]] for v in vv])
    assert len(rows)==sum(distrib.values())
    full=(1<<len(rows))-1
    cols=transpose(rows,len(vv))
    variables=defaultdict(int)
    for i,c in enumerate(cols):variables[min(c,full-c)]|=1<<i
    ports=[];source=0
    for a,b in placements(S):
        j=next(vv.index(v) for v in walk(a) if v[1]%3==1)
        key=min(cols[j],full-cols[j])
        F=variables.pop(key)
        assert F.bit_count()==10
        if 2*cols[j].bit_count()<len(rows):source+=1<<len(ports)
        else:assert 2*cols[j].bit_count()>len(rows)
        ports.append((1<<j,F))
    assert len(ports)==q
    table=Counter();seen=set(rows);local=Counter();base={}
    for X in rows:
        active=((~source)^sum(1<<i for i,(u,F) in enumerate(ports) if u&X))&((1<<q)-1)
        mobile=sum(1<<i for i,(u,F) in enumerate(ports) if X^F in seen)
        assert not active&~mobile
        k=sum((X^F in seen) for F in variables.values())+mobile.bit_count()
        local[k]+=1
        table[active]+=1
        if base.get((active,mobile),999)>k:base[active,mobile]=k
    assert local==distrib
    return source,table,base

def picks(S,count=None):
    pool=list(bits(S))
    if count is not None:
        for L in combinations(pool,count):yield sum(1<<i for i in L)
        return
    for r in range(len(pool)+1):yield from picks(S,r)

@lru_cache(None)
def includes(mask,q):
    return sum(1<<(mask|w) for w in picks(((1<<q)-1)^mask))

def marksets(q,D,d,src,base):
    s=2*d+6-q-4*D
    lam=q-3+2*D-d
    allbits=(1<<q)-1
    if s<0 or s>q:return
    for n in range(1+(s//2 if D else 0)):
        for minus in picks(allbits,n):
            for zero in picks(allbits-minus,s-2*n):
                occupied=zero|minus
                unit=allbits-occupied
                if (unit&src).bit_count()-(minus&src).bit_count()!=lam:continue
                W=includes(0,q) if q!=4 or D else 1
                for h in bits(occupied):W&=~includes(1<<h,q)
                for (a,b),v in base.items():
                    may=v-(b&occupied).bit_count()-(a&minus).bit_count()-lam
                    if may<0:
                        W=0;break
                    for violation in picks(b&~a&unit,may+1):W&=~includes(violation,q)
                    if not W:break
                for marked in bits(W):yield zero,minus,marked

@lru_cache(None)
def model(l,h):
    # (D/352)*(19), plus (352*25-464*19)/352, divided by 25.
    # This matrix is 25 times the boundary interpolator after multiplication
    # by 352.  Its row sums are 25*352 and 6*352.
    a,b=1,1
    for _ in range(h):
        if scale_unit==32:
            # Compute (D-16I) from D itself. The denominator 32 is
            # applied independently on the rows in reg and special.
            a,b=400*a+64*b-16*a,96*a+16*b-16*b
        else:
            a,b=((352*25-464*19)*a+19*(400*a+64*b),
                 (352*25-464*19)*b+19*(96*a+16*b))
    if l==-1:return 16*a-64*b,-96*a+400*b
    for _ in range(l):a,b=400*a+64*b,96*a+16*b
    return a,b

def factor(t,v):
    a,b=((14,3) if scale_unit==32 else (25,6)) if t else (1,1)
    return (48*a+8*b,8*a) if v else (a,b)

def evaluate(table,legs,outside=None):
    v=w=0
    for mask,c in table.items():
        for i,(x,y) in legs:c*=y if mask&i else x
        if outside and mask&outside:w+=c
        else:v+=c
    return v,w

def reg(q,d,Z,W,table,info):
    if not (Z|W):return
    info['patterns']+=1
    for j in bits(Z|W):
        r=1<<j
        T=W&~r
        for H in picks(Z&~r):
            flags=T|H
            k=flags.bit_count()
            legs=[]
            for i in bits((Z|W)&~r):
                u=1<<i
                if not (u&(flags|Z)):continue
                legs.append((u,factor(flags&u,Z&u)))
            x,y=evaluate(table,legs,r)
            a,b=model(Z.bit_count()//2,k)
            if W&r:a,b=48*a+8*b,8*a
            a<<=d;b<<=d
            x*=scale_unit**k;y*=scale_unit**k
            assert x>=a and x+y>=a+b
            info['checks']+=1
            if x==a and y==b:
                info['equal']+=1
                assert q==4 and d==0 or not Z
                info['by_count'][W.bit_count()]+=1

Fdata=None
def combine(pair,second):
    return tuple(x*y for x,y in zip(pair,second))

@lru_cache(None)
def inputs(w,bonus):
    fsrc,ftab=Fdata
    options=set()
    for n in (1,2):
        for left in product((0,1),repeat=n):
            if sum(left)!=1-w:continue
            for tight in product((0,1),repeat=n):
                p=(1,1)
                for t,v in zip(tight,left):p=combine(p,factor(t,v))
                options.add((p,sum(tight),0))
    if w==1 and bonus:
        for T in product((0,1),repeat=3):
            for j in range(4):
                children=[v for v in range(4) if (fsrc>>j&1)!=(fsrc>>v&1)]
                assert len(children)==2
                dom=evaluate(ftab,[(1<<v,factor(t,1)) for v,t in zip(children,T)],1<<j)
                p=combine(dom,factor(T[2],1))
                options.add((p,sum(T),1))
    return sorted(options)

def special(q,D,d,Z,N,W,table,info):
    jj=list(bits(Z|N|W))
    info['patterns']+=1
    for opts in product(*(inputs((-1 if N>>i&1 else 0 if Z>>i&1 else 1),d==2) for i in jj)):
        surplus=sum(v[2] for v in opts)
        if surplus+d>3:continue
        cost=evaluate(table,[(1<<i,v[0]) for i,v in zip(jj,opts)])[0]
        power=sum(v[1] for v in opts)
        m=(Z.bit_count()+2*N.bit_count()-D)//2+2*surplus
        a,b=model(m,power)
        scale=(256 if m<0 else 1)*scale_unit**power
        assert cost*scale>(56*a+8*b)*2**(d+surplus)
        info['checks']+=1

def samples(q,D):
    if D:
        for R in json.loads((ROOT/'data'/'short.json').read_text())[str(q)]['list']:
            yield R['shape'],R['dist']
    else:
        import gzip
        A=json.loads(gzip.decompress((ROOT/'data'/f'rim{q}.json.gz').read_bytes()))
        yield from A.items()

def audit():
    global Fdata
    stats=json.loads((ROOT/'data'/'least.json').read_text())
    grand=0;pairings=0
    for q,D in ((4,0),(6,0),(8,0),(10,0),(12,0),(2,2),(4,2),(5,1),(7,1)):
        out={}
        baseD=max(0,(q-6+4*D+1)//2)
        for d in range(baseD,4):
            if 2*d+6-q-4*D>q:continue
            out[d]=dict(patterns=0,checks=0,equal=0)
            if D==0:out[d]['by_count']=Counter()
        lo=None;keep=0
        for s,hist in samples(q,D):
            vals=Counter({int(x):y for x,y in hist.items()})
            f=min(vals)
            if f<min(q-3+2*D-d for d in out):continue
            src,table,base=measured(dec(s),q,vals)
            pairings+=1
            if D==0:
                if q==4:Fdata=src,table
                if q==6:assert src.bit_count()==3
                if f==q//2:
                    lo=min(sum(table.values()),lo or sum(table.values()))
                    if q>4 and sum(table.values())==2**(q//2+3):
                        for Z,N,W in marksets(q,D,baseD,src,base):
                            if W and all(sum(n for a,n in table.items() if a&(1<<i))==2**(q//2)
                                         for i in bits(W)) and all((a&W).bit_count()<=1 for a in table):
                                keep+=1;break
            for d in out:
                if f<q-3+2*D-d:continue
                for Z,N,W in marksets(q,D,d,src,base):
                    if D:special(q,D,d,Z,N,W,table,out[d])
                    else:reg(q,d,Z,W,table,out[d])
        for d,record in out.items():
            label=('F' if (q,D)==(4,0) else str(q))+'-'+str(d)
            assert stats[label]==json.loads(json.dumps(record)),(label,record,stats[label])
            grand+=record['checks']
        if not D and q!=4:
            inst=stats['instances'][str(q//2)]
            assert inst['standalone']==lo and len(inst['attach'])==keep
        print('q,D',q,D,'partial checks',grand,'PASS',flush=True)
    assert grand==753240
    print('Full numerical local inequalities checked twice.',pairings,'original graphs.',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--integral',action='store_true',
                        help='Use the integral basis in note 23')
    if parser.parse_args().integral:
        scale_unit=32
        print('Integral basis via D-16I, scaled by 32')
    audit()
