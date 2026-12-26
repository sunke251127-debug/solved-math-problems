"""Test the independent finite-count route in notes/04. No contour tracing.
Run with python -B -X utf8 code/discrete.py --exe ./enumerate14.
"""
from lattice import *
from chain import chain
from stress import kinds,oddcores
from geometry import adj
import subprocess,json,argparse,gzip

def chi(A):
    V=adjacency(A)
    return len(V)+len(A)-sum(map(len,V.values()))//2

def e_num(A):return sum(len(near(p)&A) for p in A)//2

def poly(A,stats):
    R=adj(A);d={};p=0
    for t in R:
        a=[step(t,i) in A for i in range(6)]
        d[t]=sum(c and not a[j-1] for j,c in enumerate(a))
        p+=sum(a)
    conv=Counter()
    for t in A:
        for i in range(6):
            u=step(t,i);v=step(t,i+1)
            if u in R and v in R:conv[tuple(sorted([u,v]))]+=1
    degree=Counter()
    for (u,v),n in conv.items():
        assert n in (1,2)
        degree[u]+=n;degree[v]+=n
    ch=chi(A)
    assert ch<=1 and sum(d.values())==sum(conv.values())==p//2+3*ch
    assert all(degree[t]==2*d[t] for t in R)
    short=[]
    for (u,v),n in conv.items():
        if n==2:
            stats['parallel']+=1
            if d[u]==d[v]==1:
                assert near(u)-A=={v} and near(v)-A=={u}
                short.append({u,v})
    assert len(short)<=1-ch
    if short:
        stats['two_cell_holes']+=len(short)
        assert chi(A.union(*short))==ch+len(short)
    if ch==1: assert all(i>0 for i in d.values())
    return p,d,conv

def check(P,stats):
    if P.n==1:return
    dom={p:t for t,A in P.inter.items() for p in A}
    I=0
    for t,S in P.inter.items():
        stats['terminals']+=1
        g=adjacency(S)
        assert set(g)==P.blocks[t] and chi(S)==1
        opposite=t in P.sinks
        cnt=Counter(x for p in S for x in walk(p))
        inside=sum(n==3 and black(v)==opposite for v,n in cnt.items())
        tips={v for v in g if black(v)!=opposite and len(g[v])==2 and all(len(g[w])==2 for w in g[v])}
        assert len(tips)+inside>=2
        for p in S:
            a=sum(v in tips for v in walk(p))
            b=sum(cnt[v]==3 and black(v)==opposite for v in walk(p))
            assert len(near(p)&S)+a>=2+b
    for C in P.other:
        assert chi(C)==1
        Q=set().union(*(P.faces[p] for p in C))
        I+=len(Q)
        long={}
        short=set()
        for t in Q:
            contact=C&P.touch[t]
            pairs=[(u,v) for u in contact for v in near(u)&P.inter[t]]
            ends=Counter(p for a,b in pairs for p in set(walk(a))&set(walk(b)))
            s=len(pairs);l=len(contact)
            assert s-sum(x==2 for x in ends.values())==1
            assert len(ends)==s+1 and all(i in (1,2) for i in ends.values())
            if len(contact)>1:long[t]=(s,l)
            else:short.update(contact)
        if any(len(P.faces[p])==2 for p in C):continue
        B=C-short
        if not B:continue
        stats['expansions']+=1
        assert chi(B)==1
        p,d,e=poly(B,stats)
        T=set(d)&dom.keys()
        U=set(d)-T
        w=sum(d[v] for v in U);j=len(long)
        assert sum(d[v] for v in T)==sum(s-l+1 for s,l in long.values())
        assert sum(n for (v,u),n in e.items() if v in T and u in T)==sum(s-l for s,l in long.values())
        assert sum(n for (v,u),n in e.items() if v in U and u in U)==w-j
        assert sum(n-1 for (v,u),n in e.items() if v in U and u in U)<=2*(w-len(U))
        assert e_num(U)>=2*len(U)-w-j>=3*len(U)-2*w-j
        A=B|U
        np,nd,ne=poly(A,stats)
        assert np==6*len(U)-p+2*sum(s for s,l in long.values())-2*e_num(U)
        issues=0;curves=0
        for t in Q:
            L=P.inter[t]
            a=sum(n for (u,v),n in ne.items() if u in L and v in L)
            b=sum(n for (u,v),n in ne.items() if (u in L)!=(v in L))
            assert a>=len(C&P.touch[t]); curves+=a
            assert a>0 and b%2==0 and (a+b>=3 or (a,b)==(2,0))
            issues+=a+b<3
        x=sum(len(P.faces[p])==1 for p in C)
        z=len(C)-x
        assert 2*len(Q)+x<=2*len(Q)+curves<=np//2+3
        L=sum(v for u,v in long.values()); S=sum(u for u,v in long.values())
        assert 4*x+2*z-7*len(Q)+10>=L+S-4*j>=L>=2*j
        stats['long_interfaces']+=j
        if 4*x+2*z-7*len(Q)+10<=2 and len(Q)+4*(4*x+2*z-7*len(Q)+10)<=12:
            assert j==0
        if not z and len(B)>1:
            assert all(len(short & near(p))<=1 for p in B)
            assert len(C)<=2*len(B)
        assert issues<=1-chi(A)
        assert 3*len(Q)<=sum(nd.values())+issues<=np//2+3
    assert I+1==len(P.other)+len(P.terminals)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exe',type=Path,required=True)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    pm=[dec(s) for s in subprocess.check_output([str(args.exe.resolve()),'--small-perfect'],
        stderr=subprocess.STDOUT).decode().splitlines() if ':' in s]
    assert len(pm)==18360
    ans={}
    for name,seq in kinds(pm):
        stats=Counter()
        for S in seq:
            stats['graphs']+=1
            check(Poset(S),stats)
        print(name,dict(stats),flush=True)
        ans[name]=dict(stats)
    stats=Counter()
    for B in oddcores():
        poly(B|adj(B),stats)
    for k in range(1,7):
        voids={(4*j,4*l+t) for j in range(k) for l in range(k) for t in (0,1)}
        A={ (x,y) for x in range(-1,4*k) for y in range(-1,4*k) }-voids
        assert chi(A)==1-k*k
        poly(A,stats)
    assert stats['two_cell_holes']>=91
    ans['artificial']=dict(stats)
    print('extra cells with holes tested',dict(stats),flush=True)
    path=ROOT/'data'/'discrete.json'
    text=json.dumps(ans,sort_keys=True,indent=2)+'\n'
    if args.write:path.write_text(text,encoding='utf8')
    else:assert path.read_text('utf8')==text
if __name__=='__main__':main()
