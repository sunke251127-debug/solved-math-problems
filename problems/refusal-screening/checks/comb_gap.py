"""The two-refusal comb. A=1 and B_infinity=B_1=T-1, including the joint goal.
A group can either be a singleton or give any member access to a common idle project.
"""
from pathlib import Path
from itertools import combinations
from instances import Model,certify_instance
from oracle import build
from two import exact
import csv,json
OUT=Path(__file__).resolve().parent/'结果'

def comb_game(T):
    assert T>=2
    names=[];prefs=[];g=[];root={}
    owner={'p':'H','dummy':'H'}
    caps={'H':1}
    def layer(previous,w,label):
        S='S'+label
        caps[S]=w
        X='X'+label
        owner[X]=S
        us=[]
        for x in range(w):
            u=len(names)
            g.append({})
            name=label+'_'+str(x+1);old='P'+name
            names.append(name)
            us.append(u);owner[old]=S
            if previous is None:
                root[u]=1
                preferred='p'
            else:
                vs,preferred=previous
                for v in vs:g[v][u]=1
            prefs.append([preferred,old])
        return us,X
    def pairs(last,k,prefix):
        result=[]
        for c in 'LR':
            mid=layer(last,k,prefix+c+'M')
            end=layer(mid,k,prefix+c+'E')
            result.append((mid[0],end[0]))
        return result
    spine=None
    stages=[]
    for i in range(1,T-1):
        x=layer(spine,1,'X'+str(i))
        a=layer(spine,1,'A'+str(i))
        b=layer(spine,1,'B'+str(i))
        gates=[];chain=[b[0][0]];prev=a
        for j in range(T-i-2):
            prev=layer(prev,2,f'G{i}_{j}')
            gates.append(prev[0])
        fork=pairs(prev,1,'F'+str(i))
        for j in range(T-i):
            b=layer(b,1,f'D{i}_{j}')
            chain.append(b[0][0])
        stages.append((x[0][0],a[0][0],chain,gates,fork))
        spine=x
    final=pairs(spine,2,'Z')
    names.append('dummy');prefs.append(['dummy'])
    g.extend([{},root])
    return Model(names,g,prefs,owner,caps,{}),stages,final

def mark(pairs):
    return pairs[0][1][0]

def execute(g,stages,final,F,static):
    pos=g.n
    score=0
    known={}
    def ask(u):
        if u not in known: known[u]=u not in F
        return known[u]
    def take(u):
        nonlocal pos,score
        assert g.graph[pos][u]==1
        if u in F:return False
        pos=u;score+=1
        return True
    def first(xs):return any(take(u) for u in xs)
    def fork(choice):
        l,r=choice
        if ask(mark(choice)) and first(l[0]):
            assert take(mark(choice))
        else: assert first(r[0]) and first(r[1])
    if static:
        for *_,p in stages: ask(mark(p))
        ask(mark(final))
    for x,a,chain,gates,pairs in stages:
        if take(x):continue
        if take(a):
            for gate in gates:assert first(gate)
            fork(pairs)
        else:
            for u in chain: assert take(u)
        break
    else:fork(final)
    return score,len(known)

def run():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for T in range(2,11):
        g,stages,final=comb_game(T)
        if T==4:(OUT/'comb_T4.json').write_text(json.dumps(g.render(),indent=2)+'\n',encoding='utf8')
        p,L=certify_instance(g)
        assert L==T
        N=0
        for z in range(3):
            for f in combinations(range(g.n),z):
                N+=1
                for static in [True,False]:
                    score,paid=execute(g,stages,final,set(f),static)
                    assert score==T and (paid==T-1 if static else paid<=1)
        # Explicit minimax tree even for arbitrarily many front batches (at most b
        # nonempty batches with budget b), plus the antichain solver on larger models.
        ans=['-']*4
        if T<=4:
            least,_,clear,*_=build(g.graph,2,T)
            ans=[least(mode,T-1) for mode in [0,1,2,T]]
            clear()
            assert ans==[1,T-1,T-1,T-1]
        ant=['-']*3
        if T<=7:
            ant=list(exact(g.graph,T))
            assert ant==[1,T-1,T-1]
        row=[T,g.n,p,N,*ans,*ant]
        rows.append(row);print(row,flush=True)
    with (OUT/'comb.csv').open('w',newline='',encoding='utf8') as fp:
        wr=csv.writer(fp)
        wr.writerow('T n prefixes full_worlds A B1 B2 B_inf ant_A ant_B1 ant_B2'.split())
        wr.writerows(rows)
if __name__=='__main__':run()
