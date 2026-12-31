"""Weighted student-project matching with strict two-choice preferences.

Each student keeps the current project (score 0) or improves to the one
ranked above it (score 1). Each project holds one student. Supervisor
limits apply to all projects they offer together. The initial assignment
is feasible and fixed refusals require their current projects.

python ranked_flow.py
python ranked_flow.py ranked.json --refuse a01 c07
python ranked_flow.py ranked.json --before
"""
from collections import Counter,deque
from pathlib import Path
import argparse,json


def example(t=12,s=1,extra=7):
    """Two-choice ranked instance for the crossing construction."""
    if t<1 or s<1 or extra<0 or t<2 and extra:raise ValueError('Bad sizes')
    cap={'New':0}
    owner={'NewProject':'New'}
    students={}
    for i in range(1,t+1):
        x=f'{i:02}'
        cap['First'+x]=cap['Last'+x]=1
        cap['Middle'+x]=0
        owner['a'+x]='First'+x
        owner['c'+x]='Last'+x
        owner['Free'+x]='Middle'+x
        students['a'+x]=['NewProject','a'+x]
        students['c'+x]=['Free'+x,'c'+x]
    for i in range(1,t+1):
        for j in range(1,t+1):
            if i==j:k=s+1
            elif i<=t//2<j:k=s+(extra if i==1 and j==t//2+1 else 0)
            else:continue
            g='Middle'+f'{j:02}'
            for k0 in range(1,k+1):
                b=f'b{i:02}_{j:02}_{k0:02}'
                students[b]=[f'a{i:02}',b]
                owner[b]=g
                cap[g]+=1
    return {'supervisor_limits':cap,'project_owner':owner,
            'new_place':'New','first_and_current':dict(sorted(students.items()))}


def solve(spec,refuse=(),after=True):
    """Return the maximum score and one optimal assignment.

    Send a unit of flow for each student. Arc cost is 0 on the better
    choice and 1 on the current project. Residual reverse arcs have
    negative costs. A queue-based label-correcting search computes each
    shortest augmenting path, starting at the zero flow.
    """
    def check(ok,msg):
        if not ok:raise ValueError(msg)
    check(isinstance(spec,dict),'Expected a JSON object')
    for k in ('supervisor_limits','project_owner','first_and_current'):
        d=spec.get(k)
        check(isinstance(d,dict) and all(isinstance(i,str) and i.strip() for i in d),
              'Expected a mapping with nonempty string keys for '+k)
    S=spec['first_and_current']
    P=spec['project_owner']
    C=dict(spec['supervisor_limits'])
    ban=set(refuse)
    check(ban<=S.keys(),'Refusal name absent from the student table')
    check(all(type(v)==int and v>=0 for v in C.values()),'Quota must be a nonnegative integer')
    check(all(isinstance(v,str) and v in C for v in P.values()),'Unknown owner')
    used=set()
    for y in S.values():
        check(isinstance(y,list) and len(y)==2 and y[0]!=y[1] and
              all(isinstance(p,str) and p in P for p in y),'Expected [first, current]')
        check(y[1] not in used,'Current projects must be distinct')
        used.add(y[1])
    check(all(v<=C[u] for u,v in Counter(P[p] for p in used).items()),
          'The initial assignment is over quota')
    new=spec.get('new_place')
    check(isinstance(new,str) and new in C,'Unknown supervisor for new place')
    if after:C[new]+=1
    # Disjoint blocks of node IDs for students, projects and supervisors.
    iS={x:k for k,x in enumerate(S)}
    iP={x:k+len(S) for k,x in enumerate(P)}
    iC={x:k+len(S)+len(P) for k,x in enumerate(C)}
    source=len(S)+len(P)+len(C)
    sink=source+1
    G=[[] for _ in range(sink+1)]
    def connect(u,v,cap,cost):
        a=[v,len(G[v]),cap,cost]
        b=[u,len(G[u]),0,-cost]
        G[u].append(a)
        G[v].append(b)
        return a
    record={}
    for x,options in S.items():
        connect(source,iS[x],1,0)
        for k,p in enumerate(options):
            if k or x not in ban:
                record[x,p]=connect(iS[x],iP[p],1,k)
    for p,u in P.items():connect(iP[p],iC[u],1,0)
    for u,v in C.items():connect(iC[u],sink,v,0)
    cost=0
    for _ in S:
        d=[float('inf')]*len(G)
        d[source]=0
        parent=[None]*len(G)
        q=deque([source])
        pending={source}
        while q:
            u=q.popleft()
            pending.remove(u)
            for e in G[u]:
                v,r,c,w=e
                if c and d[v]>d[u]+w:
                    d[v]=d[u]+w
                    parent[v]=(u,e)
                    if v not in pending:
                        q.append(v)
                        pending.add(v)
        if parent[sink] is None:raise ArithmeticError('Missing assignment')
        u=sink
        while u!=source:
            v,e=parent[u]
            G[u][e[1]][2]+=1
            e[2]-=1
            u=v
        cost+=d[sink]
    M={x:p for (x,p),e in record.items() if not e[2]}
    check(len(M)==len(S)==len(set(M.values())),'Capacity mismatch')
    check(all(v<=C[u] for u,v in Counter(P[p] for p in M.values()).items()),'Owner mismatch')
    check(all(M[x]==S[x][1] for x in ban),'Fixed refusal violated')
    score=sum(M[x]==S[x][0] for x in S)
    check(score==len(S)-cost,'Flow and assignment costs disagree')
    return score,M


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',nargs='?',type=Path)
    ap.add_argument('--refuse',nargs='*',default=[])
    ap.add_argument('--before',action='store_true')
    ap.add_argument('--write',type=Path,help='Write one matching to a new JSON file')
    args=ap.parse_args()
    data=json.loads(args.input.read_text(encoding='utf-8-sig')) if args.input else example()
    score,M=solve(data,args.refuse,not args.before)
    moves={x:p for x,p in M.items() if p==data['first_and_current'][x][0]}
    print('Score',score,'students',len(M),'moved to first choice',moves)
    if args.write:
        with args.write.open('x',encoding='utf8') as f:
            json.dump({'score':score,'assignment':M},f,ensure_ascii=False,indent=2)
            f.write('\n')
