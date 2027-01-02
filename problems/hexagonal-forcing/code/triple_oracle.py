"""Exact depth and mean cost for two measurements on an order-ten optimum.

The finite rows are read from cuts10.json. Their multiplicities here come
from books10.json. In the proof they are also matched to 32 independent
CountsClasses theorems. Zero-based indices occur only in the calculations.
"""
from functools import lru_cache
from itertools import combinations
import argparse
import json
from adaptive10 import DATA, ROWS, ALL, FULL, HIDDEN, split, choices, answer

TREES = json.loads((DATA/"books10.json").read_text(encoding="utf8"))["trees"]
assert [r["index"] for r in TREES] == list(range(1,33))
WEIGHTS = [sum(t["count"] for t in r["types"].values()) for r in TREES]
FORKS = [(), (40,49,79), (27,62,79), (49,49,70), (49,57,62)]
SIDES = [tuple(x for x in range(1,84)
               for _ in range(max(0, row.get(x+2,0)-row.get(86-x,0))))
         for row in ROWS]
LABEL = [FORKS.index(t) for t in SIDES]
LABELS = list(range(32))
MENUS = [[], [2], HIDDEN, [2]+HIDDEN]


@lru_cache(None)
def members(bits):
    return tuple(i for i in range(32) if (bits >> i)&1)


class Solver:
    def __init__(self, ban, target, weights):
        self.cols = [m for m in ALL if m not in ban]
        self.target, self.weights = target, weights
        self.memo = {}
        self.level = {}
        self.compute(0)
        self.compute(FULL)
        self.states = sorted(self.memo, key=lambda u:(-u.bit_count(),u))

    def mass(self,u):
        return sum(self.weights[i] for i in members(u))

    def compute(self,u):
        if u in self.memo:
            return self.memo[u]
        if len({self.target[i] for i in members(u)}) < 2:
            height, price = 0, 0
        else:
            children = [[self.compute(t) for t in sub] for m,sub in choices(u,self.cols)]
            height = 1+min(max(h for h,_ in r) for r in children)
            price = self.mass(u)+min(sum(v for _,v in r) for r in children)
        self.memo[u] = height,price
        return height,price

    def option(self,u,m,h):
        parts = split(u,m)
        if u in parts:
            return None
        if h is None:
            return self.mass(u)+sum(self.memo[t][1] for t in parts)
        if max(self.memo[t][0] for t in parts) >= h:
            return None
        return self.mass(u)+sum(self.capped(t,h-1) for t in parts)

    def capped(self,u,h):
        assert self.memo[u][0] <= h
        if self.memo[u][0] == 0:
            return 0
        if (u,h) not in self.level:
            self.level[u,h] = min(x for m in self.cols
                                  if (x:=self.option(u,m,h)) is not None)
        return self.level[u,h]

    def starters(self):
        d = self.memo[FULL][0]
        return [m for m in self.cols if self.option(FULL,m,d) is not None]

    def plan(self,h=None,u=FULL,initial=None):
        if self.memo[u][0] == 0:
            return self.target[members(u)[0]] if u else 0
        a = self.cols if initial is None else [initial]
        _,m = min((v,m) for m in a if (v:=self.option(u,m,h)) is not None)
        shift = 16 if m==2 else 0
        return [m,{j+shift:self.plan(None if h is None else h-1,r)
                   for j,r in enumerate(split(u,m)) if r}]

    def run(self,t):
        depths = []
        for i,label in enumerate(self.target):
            probe,d = t,0
            while isinstance(probe,list):
                m,sub = probe
                assert m in self.cols
                probe = sub[answer(i,m)]
                d += 1
            assert probe == label
            depths.append(d)
        return max(depths),sum(a*b for a,b in zip(self.weights,depths)),depths

    def frontier(self):
        d,value = self.memo[FULL]
        data = []
        for h in range(d,33):
            v = self.capped(FULL,h)
            first = [m for m in self.cols if self.option(FULL,m,h)==v]
            t = self.plan(h)
            depth,total,D = self.run(t)
            assert total == v and depth <= h
            data.append(dict(cap=h,total=v,first=first,plan=t,depths=D))
            if v == value:
                break
        assert v == value
        assert first == [m for m in self.cols if self.option(FULL,m,None)==value]
        return data


def fixed():
    pairs = {}
    for i,j in combinations(range(32),2):
        if LABEL[i] != LABEL[j]:
            edge = tuple(m for m in ALL if answer(i,m)!=answer(j,m))
            assert edge
            pairs.setdefault(edge,(i+1,j+1))
    small = [e for e in pairs if not any(set(b)<set(e) for b in pairs)]
    def succeeds(key,edges):
        return all(not key.isdisjoint(edge) for edge in edges)
    for n in range(1,18):
        good = [k for k in combinations(ALL,n) if succeeds(set(k),small)]
        if good:
            break
    # An irredundant set of witnesses for all failing sets at this length.
    bad = [set(k) for k in combinations(ALL,n) if k not in good]
    for edge in sorted(small,key=len,reverse=True):
        rem = [e for e in small if e!=edge]
        if not any(succeeds(k,rem) for k in bad):
            small = rem
    return good,[(pairs[e],e) for e in small]


def report():
    assert sum(WEIGHTS)==2210800
    count = [sum(WEIGHTS[i] for i in range(32) if LABEL[i]==j) for j in range(5)]
    assert count == [2051671,117400,1950,12370,27409]
    keys,witnesses = fixed()
    print("Fixed",len(keys),"of size",len(keys[0]),"witness pairs",len(witnesses))
    cases = []
    for task,target,wt in [("profiles",LABEL,WEIGHTS), ("trees",LABELS,WEIGHTS),
                           ("uniform",LABEL,[1]*32)]:
        for b in (MENUS if task!="uniform" else [[]]):
            s = Solver(b,target,wt)
            front = s.frontier()
            print(task,b,[r["total"] for r in front],[r["first"] for r in front])
            cases.append(dict(task=task,hidden=b,starts=s.starters(),frontier=front))
    return dict(labels=LABEL,shapes=WEIGHTS,totals=count,fixed=keys,obstructions=witnesses,
                policies=cases)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    path = DATA/"triple_oracle.json"
    out = json.dumps(report(),ensure_ascii=False,indent=2)+"\n"
    if args.write:
        path.write_text(out,encoding="utf8",newline="\n")
    if path.read_text(encoding="utf8") != out:
        raise ValueError("Stale decision trees")
