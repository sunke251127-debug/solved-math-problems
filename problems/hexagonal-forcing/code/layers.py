"""Sharp stability family from note 13. All integer coordinates.
Usage: python code/layers.py 19 3 2 --file instance.json
           k=19, h=H(19)+3, two fully surrounded cells.
"""
from lattice import *
from chain import unit,H,chain
from cuts import certificate
from collections import Counter
import argparse,json

def add(S,a,b):
    return frozenset((x+a,y+b) for x,y in S)

def tau(S):
    return frozenset((y,x) for x,y in S)

def rho(S):
    return frozenset((-y,x+y) for x,y in S)

def links(A,B):
    return [(a,b) for a in A for b in near(a)&B]

def wheel_block():
    W=frozenset({(0,0)}|set(D))
    A=add(tau(unit(3)),-2,-4)
    B=add(unit(2),3,-2)
    J=add(rho(rho(unit(2))),-1,3)
    C=add(tau(unit(3)),0,7)
    assert Poset(W).n==1
    table=((A,(-1,-1)),(B,(2,-1)),(J,(-1,2)))
    for X,p in table:
        P=Poset(X)
        assert len(X&W)==2 and X&W==near(p)&W
        assert len(links(X-W,W))==2 and {q for q,t in links(X-W,W)}=={p}
        assert any(P.inter[t]==X&W for t in P.sinks)
    assert all(not links(X-W,Y-W) for (X,_),(Y,_) in combinations(table,2))
    assert not links(C,W|A|B) and links(J,C)==[((-1,5),(-1,6))]
    U=W|A|B|J|C
    assert min(U)==(-4,-4) and max(U)==(5,-3)
    assert len(U)==71 and valid(U)
    return U

def family(k,e,j):
    assert k>=8*j+3 and 0<=j<=e
    n,r=divmod(k-3,4)
    W=wheel_block()
    last=tau(unit(3+r))
    pieces=[W]*j+[last]+[unit(2),tau(unit(3))]*(n-2*j)
    S=frozenset()
    for i,U in enumerate(pieces):
        if S:
            a,b=max(S);x,y=min(U)
            U=add(U,a+1-x,b-y)
            assert not S&U and links(S,U)==[(max(S),min(U))]
        if i<j:assert U==add(W,i*10,i)
        S|=U
    a,b=max(S)
    L=frozenset((a+x,b) for x in range(1,e-j+1))
    assert not L or links(S,L)==[((a,b),(a+1,b))]
    return S|L

def inner(S):
    return {x for x in S if near(x)<=S}

def rank(S):
    g=adjacency(S)
    freq=Counter(v for p in S for v in walk(p))
    A={x for x,n in freq.items() if n==3}
    edges=sum(len(g[u]&A) for u in A)//2
    c=len(components(A,lambda x:g[x]))
    assert edges-len(A)+c==len(inner(S))
    return len(A),edges,c

def example(k,e,j,direct=False):
    S=family(k,e,j)
    assert len(S)==H(k)+e and valid(S)
    assert inner(S)=={(10*i,i) for i in range(j)}
    P=Poset(S)
    b=certificate(P,check=direct)
    assert b['s']==b['t']==k and b['passes']
    assert sum(1 for i in P.terminals if len(P.touch[i])==3)==j
    n,m,c=rank(S)
    return dict(k=k,h=len(S),e=e,j=j,cells=enc(S),inside=enc(inner(S)),
        interior_graph=[n,m,c],vertices=len(P.g),scc=P.n,local=b)

def audit(write=False,exe=None):
    saved=[example(*row,direct=True) for row in
           [(11,1,1),(19,2,2),(22,4,2),(37,4,4),(51,7,6)]]
    if exe:
        from verifycat import evaluate
        result=next(evaluate(exe,(saved[0]['cells']+'\n').encode()))
        assert result[:1]==(93,) and result[4:7]==(11,11,11)
        print('Direct enumeration',result[-1],flush=True)
    path=ROOT/'data'/'layers.json'
    text=json.dumps(saved,indent=2)+'\n'
    if write:path.write_text(text,encoding='utf8')
    else:assert text==path.read_text(encoding='utf8')
    n=0
    for k in (*range(3,28),31,32,48,67,83):
        for j in range((k-3)//8+1):
            for e in (j,j+3):
                item=example(k,e,j)
                n+=1
    print('wheel block',len(wheel_block()),'family checks',n,'PASS',flush=True)
    import gzip
    count=0
    for p in sorted((ROOT/'data'/'optimal').glob('k*_*.txt.gz')):
        for line in gzip.decompress(p.read_bytes()).decode().splitlines():
            if not line:continue
            S=dec(line)
            assert not inner(S) and rank(S)[0]>0
            count+=1
    print('exact optimal shapes checked for interior forest',count,'PASS',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('k',type=int,nargs='?')
    p.add_argument('e',type=int,nargs='?',default=0)
    p.add_argument('j',type=int,nargs='?',default=0)
    p.add_argument('--file',type=Path)
    p.add_argument('--write',action='store_true')
    p.add_argument('--exe',type=Path)
    a=p.parse_args()
    if a.k is not None:
        if not (0<=a.j<=a.e and a.k>=8*a.j+3):
            p.error('This family needs 0 <= j <= e and k >= 8j+3.')
        result=json.dumps(example(a.k,a.e,a.j),indent=2)+'\n'
        if a.file:a.file.write_text(result,encoding='utf8')
        else:print(result,end='')
    else:audit(a.write,a.exe)
