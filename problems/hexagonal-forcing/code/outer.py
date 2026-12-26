"""Exact realizability on the equality line h - #surrounded = H(k).
See notes/14. There are two extra systems at k=10 and 12.
Use 'python code/outer.py k j --extra d' to obtain a witness, in axial coordinates.
"""
from lattice import *
from chain import H,unit,chain
from cuts import certificate
from layers import tau,rho,inner,rank,add
import argparse,json

def cap(k):
    if k<1:raise ValueError(k)
    return max(0,(k-5)//4)+int(k in (10,12))

O=(0,0)
W=frozenset({O}|set(D))
X=add(rho(tau(unit(3))),-1,3)
L=add(tau(unit(2)),-2,-1)
R=add(unit(2),3,-2)
SL=frozenset({(-5,-2),(-7,-1),(-6,-1),(-5,-1),(-7,0)})
SR=frozenset({(7,-5),(8,-5),(7,-4),(6,-3),(7,-3)})
Y=add(tau(unit(3)),-2,-4)
Z=add(tau(unit(3)),-2,3)
V=frozenset({(-1,-2),(-2,-1),(-1,-1),(-1,0),(0,-1)})
def centre(i):
    t,s=divmod(i,2)
    return 10*t+6*s,-2*t-4*s

def g(i,S):
    a,b=centre(i)
    z=1-2*(i%2)
    return frozenset((a+z*x,b+z*y) for x,y in S)

def tile(i):return g(i,W|X|L|R)

def left_cap(p):return add(unit(p),-7-3*(p-2),0)
def right_cap(p):return add(tau(unit(p)),8,-3)

def extra_vertex_cells(S,t):
    a,b=min(S)
    return S|{(a-i,b) for i in range(1,t+1)}

def build(k,j,extra=0):
    if not (0<=j<=cap(k) and extra>=0):raise ValueError((k,j,extra))
    if j==0:return frozenset(chain(k,extra))
    if k<4*j+5:
        assert j==2 and k in (10,12)
        A=W|R|X|Y
        B=W|R|(X|Y if k==12 else Z|V)
        S=A|g(1,B)
    else:
        short=k<4*j+7
        n,t=divmod(k-4*j-(5 if short else 7),4)
        S=frozenset().union(*(tile(i) for i in range(j)))
        assert len(S)==36*j+13
        tail=(SR if short else right_cap(3)) if j%2 else (SL if short else left_cap(3))
        S=S|left_cap(3+t)|g(j-1,tail)
        for _ in range(n):
            for M in (tau(unit(2)),unit(3)):
                a,b=min(S);c,d=max(M)
                S|=add(M,a-1-c,b-d)
    return extra_vertex_cells(S,extra)

def verify(k,j,extra=0,exhaust=False):
    S=build(k,j,extra)
    assert len(S)==H(k)+j+extra and valid(S)
    assert inner(S)=={centre(i) for i in range(j)}
    P=Poset(S)
    T=certificate(P,check=exhaust)
    assert T['passes'] and T['s']==k
    for i in range(j):
        t,=[t for t in P.terminals if centre(i) in P.inter[t]]
        assert P.inter[t]==g(i,W) and len(P.touch[t])==3
    return dict(k=k,inner=j,excess=extra,outer=len(S)-j,h=len(S),cells=enc(S),vertices=len(P.g),
             edges=sum(map(len,P.g.values()))//2,interior_graph=rank(S),scc=P.n,local=T)

def six_corners():
    """The only four-cell induced trees (up to symmetry) and all phases of
    their expanded boundary. Derive the table in note 14, no catalogue input.
    """
    cores={frozenset([O])}
    def close(U):return frozenset(U).union(*(near(x) for x in U))
    for i in range(3):
        cores={frozenset(canon(U|{p})) for U in cores for p in close(U)-U if len(near(p)&U)==1}
    def path(word):
        u=O;A={u}
        for d in word:
            u=step(u,int(d));A.add(u)
        return frozenset(A)
    names={w:path(w) for w in ['000','001','010','012']}
    names['Y']=frozenset((O,D[0],D[2],D[4]))
    assert {frozenset(canon(S)) for S in names.values()}==cores and len(cores)==5
    table={}
    for name,K in names.items():
        P=close(K);U=P-K
        count=sum(len(near(p)&U) for p in U)//2
        assert len(U)==12
        if count!=12:
            assert name=='012' and count==13
            table[name]={'rejected':count};continue
        v=min(U,key=lambda p:p[::-1]);d=4;start=(v,d)
        turns=[]
        for t in range(6*len(P)):
            x=step(v,d);y=step(v,d+1)
            assert x not in P
            if y in P:v=y;d=(d-1)%6
            else:turns.append((v,d,x,y));d=(d+1)%6
            if (v,d)==start:break
        assert (v,d)==start and len(turns)==18
        cases=[]
        for t in range(3):
            J=turns[t::3]
            S=K|{p for p,d,u,v in J}|{x for p,d,u,v in J for x in (u,v)}
            assert len(S)==22 and valid(S)
            G=adjacency(S)
            diff=sum(1 if black(x) else -1 for x in G)
            n=sum(d%2 for p,d,u,v in J)
            assert n==3 or diff!=0
            cases.append([n,diff])
        table[name]={'turns':''.join(str(d) for p,d,x,y in turns),'cases':cases}
    return table

def finite_geometry():
    def links(A,B):return {(x,y) for x in A for y in near(x)&B}
    # Two parities, up to distance four. Further blocks are separated in q.
    for i in (0,1):
        A=tile(i)
        assert len(A)==49 and valid(A)
        F=g(i,L if i else R)
        B=tile(i+1)
        assert A&B==F and not links(A-F,B-F)
        C=tile(i+2)
        E=links(A,C)
        assert not A&C and len(E)==1
        assert all(x in B and y in B for x,y in E)
        for j in (3,4):
            D0=tile(i+j)
            assert not A&D0 and not links(A,D0)
    for p in (3,4,5,6):
        for U in (left_cap(p),SL):
            assert links(U,tile(0))=={((-5,-1),(-4,-1))}
            assert not U&tile(0)
    for U in (right_cap(3),SR):
        assert links(U,tile(0))=={((6,-3),(5,-3))}
        assert not U&tile(0)
    assert inner(tile(0))=={O}
    for w in (SL,SR,V):
        P=Poset(w)
        assert P.n==2 and len(P.arc)==1
    return {'neighbours':13,'distance2':1,'distance3':0,'distance4':0}

def audit(write=False,exe=None,blocks=None):
    table=six_corners()
    contacts=finite_geometry()
    print('four-cell trees',table,'PASS',flush=True)
    print('contacts',contacts,'PASS',flush=True)
    n=0;examples={};batch=[]
    for k in (*range(1,26),29,34,41,51,73,103):
        js=range(1+cap(k)) if k<35 else sorted({0,1,cap(k)//2,cap(k)})
        for j in js:
            for t in (0,3):
                large=t==0 and ((j>0 and j==cap(k) and k in (9,10,11,12,13,15,17,21,34))
                               or (k==12 and j==1))
                a=verify(k,j,t,large)
                if large:examples[f'{k}-{j}']=a
                if blocks and j and a['h']<=120:
                    from catalogue import key
                    batch.append((k,len(dec(a['cells'])),key(dec(a['cells']))))
                n+=1
    print('outer family',n,'direct coordinate and local checks PASS',flush=True)
    if blocks:
        from blockcheck import solve
        for k,h,raw in batch:
            rec,=solve(blocks,h,k,raw)
            assert rec[3:6]==(k,k,k)
        print('unrestricted tree DP',len(batch),'PASS',flush=True)
    if exe:
        from verifycat import evaluate
        for tag in ('9-1','10-2','11-1','12-2'):
            row=examples[tag]
            a,=evaluate(exe,(row['cells']+'\n').encode())
            assert a[0]==row['h'] and a[3]==row['scc'] and a[4:7]==(row['k'],)*3
            print(tag,'full enumeration',a[-1],flush=True)
    out=dict(table=table,contacts=contacts,examples=examples)
    p=ROOT/'data'/'outer.json'
    content=json.dumps(out,indent=2)+'\n'
    if write:p.write_text(content,encoding='utf8')
    else:assert p.read_text(encoding='utf8')==content
    print('outer PASS',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('k',type=int,nargs='?')
    p.add_argument('j',type=int,nargs='?')
    p.add_argument('--extra',type=int,default=0)
    p.add_argument('--write',action='store_true')
    p.add_argument('--file',type=Path)
    p.add_argument('--exe',type=Path)
    p.add_argument('--blocks',type=Path)
    a=p.parse_args()
    if a.k is not None:
        if a.k<1:p.error('k must be positive')
        j=cap(a.k) if a.j is None else a.j
        if not (0<=j<=cap(a.k) and a.extra>=0):p.error(f'0 <= j <= {cap(a.k)}, extra >= 0 required')
        content=json.dumps(verify(a.k,j,a.extra),indent=2)+'\n'
        if a.file:a.file.write_text(content,encoding='utf8')
        else:print(content,end='')
    else:audit(a.write,a.exe,a.blocks)
