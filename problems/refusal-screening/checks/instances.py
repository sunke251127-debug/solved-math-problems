"""Instances and a direct vacancy simulator. Python 3.10+, standard library only."""
from dataclasses import dataclass
from itertools import combinations
from functools import cache


@dataclass
class Model:
    names: list[str]
    # Successors use a dummy vertex n as the source. Students are 0,...,n-1.
    graph: list[dict[int, int]]
    prefs: list[list[str]]
    owner: dict[str, str]
    capacities: dict[str, int]
    private: dict[tuple[int, int], tuple[int, ...]]

    @property
    def n(self):
        return len(self.names)

    def render(self):
        return {
            "quota_before": self.capacities, "increased_group": "H", "gain_seats": 1,
            "supervisor_of_project": self.owner,
            "students": {nm: {"old": self.prefs[i][-1], "preferences": self.prefs[i]}
                         for i,nm in enumerate(self.names)},
            "arcs": {(self.names+[ "S" ])[v]: {self.names[x]:w for x,w in nx.items()}
                    for v,nx in enumerate(self.graph) if nx}
        }


def subdivision(r, d):
    # Core 1 has no earlier neighbour. The immobile dummy is the last student.
    assert r>=0 and d>=1
    m=r+2
    names=[f'C{i+1}' for i in range(m)]
    owner={'p':'H', 'dummy':'H'}
    caps={'H':1}
    g=[{} for _ in range(m)]
    prefs=[]
    private={}
    for i in range(m):
        p=f'P{i+1}'
        owner[p]=f'U{i+1}'
        caps[f'U{i+1}']=1
        x=f'X{i+1}'
        prefs.append(([x] if i else [])+['p',p])
        if i:
            owner[x]=f'V{i+1}'
            caps[f'V{i+1}']=i
    for i,j in combinations(range(m),2):
        prev=i
        indices=[]
        for h in range(1,d+1):
            x=len(names)
            names.append(f'B{i+1}_{j+1}_{h}')
            p='P'+names[x]
            t=f'V{j+1}' if h==d else 'U'+names[x]
            owner[p]=t
            if h<d:
                caps[t]=1
            prefs.append([prefs[prev][-1],p])
            g.append({})
            g[prev][x]=1
            prev=x
            indices.append(x)
        g[prev][j]=2
        private[i,j]=tuple(indices)
    names.append('D')
    prefs.append(['dummy'])
    g.extend([{},dict.fromkeys(range(m),1)])
    return Model(names,g,prefs,owner,caps,private)


def branches(r,T):
    names=[]
    owner={'p':'H','dummy':'H'}
    caps={'H':1}
    g=[]
    prefs=[]
    roots={}
    for i in range(r+1):
        prev='p'
        for t in range(T):
            u=len(names)
            names.append(f'U{i+1}_{t+1}')
            p='P'+names[u]
            owner[p]=names[u]
            caps[names[u]]=1
            prefs.append([prev,p])
            if not t:
                roots[u]=1
            else:
                g[-1][u]=1
            g.append({})
            prev=p
    names.append('D')
    prefs.append(['dummy'])
    g.extend([{},roots])
    return Model(names,g,prefs,owner,caps,{})


def certify_instance(mod):
    """Reconstruct actions from the occupied projects and actual quotas at every prefix.
    Independent of both game solvers. Uniqueness before adding a seat follows here by
    forced old-project propagation starting at the filled dummy group.
    """
    from collections import Counter
    old=[p[-1] for p in mod.prefs]
    occupied=set(old)
    assert len(occupied)==mod.n and all(len(set(p))==len(p) for p in mod.prefs)
    used=Counter(mod.owner[p] for p in old)
    assert used==mod.capacities
    assert all(p in mod.owner for ps in mod.prefs for p in ps)
    # Prove uniqueness without using directed arcs: a project occupied by a forced
    # student or offered by a saturated forced group is unavailable to everyone else.
    fixed=set()
    while len(fixed)<mod.n:
        taken={old[i] for i in fixed}
        full=Counter(mod.owner[p] for p in taken)
        force={i for i,ps in enumerate(mod.prefs) if i not in fixed and
               all(p in taken or full[mod.owner[p]]>=mod.capacities[mod.owner[p]] for p in ps[:-1])}
        assert force
        fixed.update(force)
    caps=mod.capacities.copy()
    caps['H']+=1
    count=0
    maxgain=0
    def walk(v,moved,score):
        nonlocal count,maxgain
        count+=1
        maxgain=max(maxgain,score)
        acts={}
        for i,ps in enumerate(mod.prefs):
            if i in moved: continue
            for k,p in enumerate(ps[:-1]):
                if p in occupied: continue
                h=mod.owner[p]
                if used[h]-(h==mod.owner[old[i]])<caps[h]:
                    assert i not in acts, (i,p,v)
                    acts[i]=(p,len(ps)-1-k)
        assert {i:w for i,(_,w) in acts.items()}==mod.graph[v],(v,acts,mod.graph[v])
        for i,(p,gain) in acts.items():
            a,b=mod.owner[old[i]],mod.owner[p]
            used[a]-=1
            used[b]+=1
            occupied.remove(old[i])
            occupied.add(p)
            walk(i,moved|{i},score+gain)
            occupied.remove(p)
            occupied.add(old[i])
            used[a]+=1
            used[b]-=1
    walk(mod.n,set(),0)
    return count,maxgain


def offline(g,r):
    n=len(g)-1
    @cache
    def dp(v,f):
        return max([0]+[w+dp(i,f) for i,w in g[v].items() if not (f>>i)&1])
    vals=[]
    for group in combinations(range(n),r):
        vals.append(dp(n,sum(1<<u for u in group)))
        if dp.cache_info().currsize>30000: dp.cache_clear()
    return dp(n,0),min(vals)
