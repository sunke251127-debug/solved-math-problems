"""Exact refusal thresholds in a three-layer network. Standard library.

Usage
  python layers.py
  python layers.py network.json --budget 13 [--csv thresholds.csv]

JSON has two required keys "left_middle" and "middle_right", each a list
of directed [student, student] pairs. Names must be nonempty strings.
Optional "left", "middle", "right" arrays add isolated vertices.
Both the result and any input remain local. Sample data are synthetic.
"""
from collections import Counter, defaultdict, deque
from itertools import product
import argparse, csv, json, math
from pathlib import Path


def crossing(t=12,s=1,extra=0):
    """Private middle vertices on every diagonal and directed cross pair."""
    if min(t,s)<1 or extra<0:raise ValueError('t,s >= 1 and extra >= 0')
    if extra and t<2:raise ValueError('A crossing requires at least two roots')
    ab,bc=[],[]
    r=t//2
    def group(i,j,k):
        for z in range(1,k+1):
            name=f'b{i:02}_{j:02}_{z:02}'
            ab.append([f'a{i:02}',name])
            bc.append([name,f'c{j:02}'])
    for i in range(1,t+1):group(i,i,s+1)
    for i,j in product(range(1,r+1),range(r+1,t+1)):
        group(i,j,s+(extra if (i,j)==(1,r+1) else 0))
    return {'left_middle':ab,'middle_right':bc}


def trees(t,s):
    b=(s+3)//2
    d=s+2-b
    ab,bc=[],[]
    for i in range(t):
        for j in range(b):
            ab.append([f'a{i}',f'b{i}_{j}'])
            for k in range(d):bc.append([f'b{i}_{j}',f'c{i}_{j}_{k}'])
    return {'left_middle':ab,'middle_right':bc}


class Layers:
    """A simple integral max-flow routine with vertex capacities.

    The BFS augmentations are polynomial. For protected-path tests every
    surviving path has an unprotected vertex, so at most n are needed.
    """
    def __init__(self,spec):
        if not isinstance(spec,dict):raise ValueError('Expected a JSON object')
        def strings(xs):
            if not isinstance(xs,(tuple,list)) or any(not isinstance(x,str) or
                not x.strip() for x in xs):raise ValueError('Use lists of nonempty names')
            return set(xs)
        left,middle,right=[strings(spec.get(k,[])) for k in ('left','middle','right')]
        def links(key,S,T):
            pairs=spec.get(key)
            if not isinstance(pairs,list):raise ValueError(f'Missing edge list: {key}')
            found=set()
            for e in pairs:
                strings(e)
                if len(e)!=2:raise ValueError('Each arc must have two endpoints')
                u,v=e
                S.add(u);T.add(v);found.add((u,v))
            return sorted(found)
        ab=links('left_middle',left,middle)
        bc=links('middle_right',middle,right)
        if left&middle or left&right or middle&right:
            raise ValueError('The student layers must be disjoint')
        self.names=sorted(left)+sorted(middle)+sorted(right)
        self.id={a:i for i,a in enumerate(self.names)}
        self.n=n=len(self.names)
        self.left=tuple(sorted(map(self.id.get,left)))
        self.right=tuple(sorted(map(self.id.get,right)))
        self.middle=tuple(sorted(map(self.id.get,middle)))
        self.edges=[(self.id[a],self.id[b]) for a,b in ab+bc]
        self.S=2*n
        self.T=2*n+1
        self.infinity=n+1
        self.large=([(self.S,i*2) for i in self.left]+
              [(i*2+1,self.T) for i in self.right]+
              [(2*i+1,2*j) for i,j in self.edges])
        pred,succ=defaultdict(list),defaultdict(list)
        for u,v in self.edges:
            pred[v].append(u);succ[u].append(v)
        self.routes=tuple((u,v,w) for v in self.middle
                         for u,w in product(pred[v],succ[v]))

    def cut(self,removed=None,protect=()):
        n,S,T=self.n,self.S,self.T
        cap=[{} for _ in range(T+1)]
        def join(a,b,capacity):
            cap[a][b]=capacity
            cap[b][a]=0
        for a,b in self.large:join(a,b,self.infinity)
        for i in range(n):
            join(2*i,2*i+1,0 if i==removed else self.infinity if i in protect else 1)
        value=0
        while True:
            parent=[-1]*(T+1)
            parent[S]=S
            Q=deque([S])
            while Q and parent[T]<0:
                x=Q.popleft()
                for y,b in cap[x].items():
                    if b and parent[y]<0:
                        parent[y]=x
                        Q.append(y)
            if parent[T]<0:break
            y=T
            amount=self.infinity
            while y!=S:
                x=parent[y]
                amount=min(amount,cap[x][y])
                y=x
            y=T
            while y!=S:
                x=parent[y]
                cap[x][y]-=amount
                cap[y][x]+=amount
                y=x
            value+=amount
            if value>=self.infinity:return math.inf,()
        chosen=tuple(i for i in range(n) if i!=removed and
                       parent[2*i]>=0 and parent[2*i+1]<0)
        if len(chosen)!=value:raise ArithmeticError('Cut extraction failed')
        return value,chosen

    def audit(self):
        t,cut=self.cut()
        best=[math.inf]*self.n
        witness=[() for _ in self.names]
        path=[() for _ in self.names]
        for route in self.routes:
            for x in route:
                if best[x]==t:continue
                k,C=self.cut(x,route)
                if k+1<best[x]:
                    best[x]=k+1
                    witness[x]=tuple(sorted(C+(x,)))
                    path[x]=route
        for i in range(self.n):
            if math.isinf(best[i]):continue
            N=set(witness[i])
            if (len(N)!=best[i] or not t<=best[i] or N.intersection(path[i])!={i}
                or not all(N.intersection(e) for e in self.routes)
                or {next(iter(Y)) for e in self.routes if len(Y:=N.intersection(e))==1}!=N):
                raise ArithmeticError('A minimum witness was not a minimal cut')
        return t,cut,best,witness,path


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',nargs='?',type=Path)
    p.add_argument('--budget',type=int,default=13)
    p.add_argument('--csv',type=Path,help='New UTF-8 CSV file with individual witnesses')
    a=p.parse_args()
    if a.budget<0:p.error('Budget must be nonnegative')
    spec=json.loads(a.input.read_text(encoding='utf-8-sig')) if a.input else crossing(extra=7)
    g=Layers(spec)
    t,cut,best,N,path=g.audit()
    print('Students',g.n,'routes',len(g.routes),'minimum blocking size',t)
    print('Counts by first pivotal budget',dict(sorted(Counter(best).items())))
    print('Budget',a.budget,'pivotal',sum(v<=a.budget for v in best))
    if a.csv:
        def cell(s):
            return "'"+s if s.lstrip().startswith(('=','+','-','@')) else s
        def encode(ids):return json.dumps([g.names[j] for j in ids],ensure_ascii=False)
        with a.csv.open('x',newline='',encoding='utf-8-sig') as f:
            out=csv.writer(f,lineterminator='\n')
            out.writerow(['学生','首次相关的预算','本次可能影响结果','最小见证名单','仅被该学生阻断的路线'])
            for i,name in enumerate(g.names):
                out.writerow([cell(name),best[i] if best[i]<math.inf else '无',
                  '是' if best[i]<=a.budget else '否',encode(N[i]),encode(path[i])])


if __name__=='__main__':main()
