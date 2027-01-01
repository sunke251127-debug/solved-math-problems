"""Construct the fixed-end example and test its two-choice assignment.

python staircase.py
python staircase.py 5 5 8 --network network.json --ranked ranked.json --verify
python staircase.py 6 8 14 --network rectangle.json --ranked options.json --verify
python staircase.py 12 12 36

At budget at least max(1,2*max(a,b)-2), every end is pivotal and the minimum
cut is min(a,b). The optimality claims for the middle and total counts use
the hypotheses in Section 9. Python 3.10+, no external packages.
"""
from collections import Counter
from pathlib import Path
import argparse,json
from contacts import audit
from layers import Layers
from ranked_flow import solve


def staircase(a,b,k):
    if min(a,b)<1 or k<0:
        raise ValueError('Use positive end sizes and a nonnegative budget')
    ends=k>=max(1,2*max(a,b)-2)
    bound=k if ends else k-1
    new={'New':0}
    owner={'NewProject':'New'}
    pref={}
    data={'left':[],'right':[],'middle':[],'left_middle':[],'middle_right':[]}
    for i in range(a):
        u=f'a{i+1:02}'
        data['left'].append(u)
        new['First'+u]=1
        owner[u]='First'+u
        pref[u]=['NewProject',u]
    for j in range(b):
        v=f'c{j+1:02}'
        data['right'].append(v)
        new['Last'+v]=1
        new['Middle'+v]=0
        owner[v]='Last'+v
        owner['Free'+v]='Middle'+v
        pref[v]=['Free'+v,v]
    for i,u in enumerate(data['left']):
        degree=min(b,bound//2+1-i)
        for j in range(degree):
            v=data['right'][j]
            other=min(a,bound//2+1-j)
            for m in range(max(1,k+2-degree-other)):
                y=f'b{i+1:02}_{j+1:02}_{m+1:02}'
                data['middle'].append(y)
                data['left_middle'].append([u,y])
                data['middle_right'].append([y,v])
                pref[y]=[u,y]
                owner[y]='Middle'+v
                new['Middle'+v]+=1
    ranked={'supervisor_limits':new,'project_owner':owner,
            'new_place':'New','first_and_current':dict(sorted(pref.items()))}
    return data,ranked


def check(g,ranked):
    t,_,p,W,_,_=audit(g)
    assert (t,p)==g.audit()[0:3:2]
    assert solve(ranked,after=False)[0]==0
    assert (solve(ranked)[0]==3)==bool(g.routes)
    seen=Counter()
    for i,x in enumerate(g.names):
        if not W[i]:
            continue
        refused={g.names[j] for j in W[i]}
        s=solve(ranked,refused)[0]
        u,result=solve(ranked,refused-{x})
        assert x in refused and len(refused)==p[i] and s<=2 and u==3
        improved=tuple(j for j,y in enumerate(g.names)
                       if result[y]==ranked['first_and_current'][y][0])
        assert i in improved and improved in g.routes
        seen[s,u]+=1
    return seen


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sizes',nargs='*',type=int,metavar='N')
    p.add_argument('--network',type=Path)
    p.add_argument('--ranked',type=Path)
    p.add_argument('--verify',action='store_true',help='Check each witness with weighted matching')
    args=p.parse_args()
    if args.sizes and len(args.sizes)!=3:
        p.error('Supply the two end sizes and budget, in that order')
    a,b,k=args.sizes or [5,5,8]
    data,ranked=staircase(a,b,k)
    g=Layers(data)
    t,_,first,_,_,_=audit(g)
    mids=set(data['middle'])
    nr=sum(q<=k and g.names[i] in mids for i,q in enumerate(first))
    assert nr==sum(c*(k-2*i-c+1) for i in range(min(a,(k+1)//2))
                   for c in [min(b,(k+1)//2-i)])
    if k>=max(1,2*max(a,b)-2):
        assert t==min(a,b) and sum(q<=k for q in first)==a+b+nr
    print('Students',g.n,'projects',len(ranked['project_owner']),
          'supervisors',len(ranked['supervisor_limits']),'minimum cut',t)
    print('Thresholds',dict(sorted(Counter(first).items())))
    print('Budget',k,'pivotal middle',nr,'pivotal total',sum(q<=k for q in first))
    if args.verify:
        if not __debug__:
            p.error('Disable -O')
        print('Score pairs',sorted(check(g,ranked).items()))
    if args.network and args.ranked and args.network.resolve()==args.ranked.resolve():
        p.error('Use different output files')
    for path,body in [(args.network,data),(args.ranked,ranked)]:
        if path:
            path.write_text(json.dumps(body,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')


if __name__=='__main__':
    main()
