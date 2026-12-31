"""Sharp leading factor 5/2 for one preliminary batch, at most two refusals.
An independent combinatorial certificate, a flow on the projection, and an
explicit check of fixed-response worlds. Python 3.10+, standard library only.
"""
from pathlib import Path
import json,csv
from itertools import combinations
from functools import cache
from collections import deque,Counter
from random import Random
from instances import Model,certify_instance,offline
from oracle import build
OUT=Path(__file__).resolve().parent/'结果'

def three(h,edges):
    # Vertex splitting with capacity one. The direct arc is treated separately.
    if (0,h+1) in edges:return [[0,h+1] for _ in range(3)]
    B=2*h+4
    out=[{} for _ in range(B)]
    for j in range(1,h+1):out[2*j][2*j+1]=1
    for j,k in edges:out[2*j+1][2*k]=1
    start=1;end=2*(h+1)
    net=[row.copy() for row in out]
    for _ in range(3):
        prev={start:-1};todo=deque([start])
        while todo and end not in prev:
            v=todo.popleft()
            for w,c in net[v].items():
                if c and w not in prev:
                    prev[w]=v;todo.append(w)
        assert end in prev
        v=end
        while v!=start:
            u=prev[v];net[u][v]-=1
            net[v][u]=net[v].get(u,0)+1
            v=u
    paths=[]
    for _ in range(3):
        p=[0];v=start
        while v!=end:
            u=next(j for j in out[v] if not net[v][j])
            net[v][u]=1
            if u%2==0:p.append(u//2)
            v=u
        paths.append(p)
    assert all(not set(a[1:-1])&set(b[1:-1]) for a,b in combinations(paths,2))
    return paths

def screen(g,T,details=False):
    # g includes source as its last row. All gains are positive integers.
    root=len(g)-1
    @cache
    def best(v):
        a=(0,())
        for u,w in g[v].items():
            t,p=best(u)
            a=max(a,(w+t,(u,)+p))
        return a
    L,base=best(root)
    assert 0<T<=L
    P=(root,)+base
    alpha=[0]
    for a,b in zip(P,P[1:]):alpha.append(alpha[-1]+g[a][b])
    h=next(i for i,a in enumerate(alpha) if a>=T)
    prefix=set(P[1:h+1])
    def trim(path):
        val=0;v=root
        for i,x in enumerate(path):
            val+=g[v][x];v=x
            if val>=T:return path[:i+1]
        raise AssertionError
    @cache
    def bypass(v,k):
        # Only the terminal is allowed to visit P[1:h+1].
        top=(0,()) if k==h+1 else (-1,())
        for u,w in g[v].items():
            if k<=h and u==P[k]:
                top=max(top,(w,(u,)))
            elif u not in prefix:
                t,p=bypass(u,k)
                if t>=0:top=max(top,(t+w,(u,)+p))
        return top
    edges=[(i,i+1) for i in range(h+1)]
    detour={}
    allowance=set(P[2:T+1])
    assert len(allowance)<=T-1
    for j in range(h):
        for k in range(j+2,h+2):
            w,sub=bypass(P[j],k)
            if w<0:continue
            gain=alpha[j]+w+((L-alpha[k]) if k<=h else 0)
            if gain<T:continue
            path=trim(P[1:j+1]+sub+(P[k+1:] if k<=h else ()))
            assert not set(P[j+1:k])&set(path)
            if k<=h and P[k] not in path:
                # Upon replacing the prefix by the main prefix, T was
                # reached before k. A terminal arc from j then exists.
                assert k==h and alpha[j]+bypass(P[j],h+1)[0]>=T
                continue
            price=len(set(path[1:])-allowance)
            charge=(min(alpha[k],T)-1 if k<=h else T)-alpha[j]
            assert price<=charge
            if j==0 and (k==h+1 or len(sub)>=2):assert price<=charge-1
            detour[j,k]=(path,price)
            edges.append((j,k))
    paths=three(h,edges)
    work=[]
    for p in paths:
        jump=[e for e in zip(p,p[1:]) if e[1]>e[0]+1]
        assert sum(detour[e][1] for e in jump)<=T-(len(p)-2)
        work.extend(jump)
    inside=sorted(x for p in paths for x in p[1:-1])
    # It is safe to test the source-gain distinction on all labels.
    # Testing on the reachable induced graph would suffice.
    ranked=all(g[root].get(u)!=w for row in g[:root] for u,w in row.items())
    M=len(inside)
    pairs=[]
    if not inside:
        colors=[[(0,h+1)]]
    elif M>=5 and not (M==5 and ranked and alpha[h]>T and h==T and (0,h) in work):
        # Color intervals. Each step keeps the two largest right endpoints.
        ends=[0,0];colors=[[],[]]
        for j,k in sorted(work):
            b=int(ends[1]<ends[0])
            ends[b]=max(ends[b],k-1)
            colors[b].append((j,k))
    else:
        for j,k in zip(inside,inside[1:]):
            if (0,k) in work and (j,h+1) in work:pairs.append([(0,k),(j,h+1)])
        assert pairs and len(pairs)>=5-M
        if M==5:pairs=[pairs[-1]]
        colors=[pairs[0],[e for e in work if e not in pairs[0]]]
        if M==3:colors=pairs
    candidates=[]
    for col in colors:
        assert all(any(j<i<k for j,k in col) for i in range(1,h+1))
        routes=[P[1:h+1]]+[detour[e][0] for e in col]
        assert not set.intersection(*(set(p) for p in routes))
        Q=set().union(*(p[1:] for p in routes));discount=None
        if col in pairs:
            (_,k),(j,_) = col
            if (j+1<k or routes[1][0]==P[k]) and not set(routes[1])&set(routes[2]):
                # At v_j one can first offer v_{j+1} for free. In the
                # all-positive cell the entire terminal bypass is ready.
                Q.remove(P[j+1]);discount=(j,k)
            assert len(Q)<=T-1+min(alpha[k],T)-2+T-alpha[j]
        candidates.append((Q,routes,discount,base))
    Q,routes,discount,main=min(candidates,key=lambda c:len(c[0]))
    limit=max(2*(T-1),(5*T-(9 if ranked else 7))//2)
    if len(Q)>limit:
        # Exceptional tight internal jumps in the strict proof.
        assert ranked and alpha[h]>T and M in (3,4)
        def value(path):
            return sum(g[v][u] for v,u in zip((root,)+path,path))
        def replace(j,k):
            w,y=bypass(P[j],k)
            return P[1:j+1]+y+P[k+1:]
        def join(R,S,x):
            return R[:R.index(x)]+S[S.index(x):]
        def record(full,other):
            assert value(full)==L and value(other)>=T
            aa,bb=trim(full),trim(other)
            if set(aa)&set(bb):return
            paid=set(aa[1:])|set(bb[1:])
            candidates.append((paid,[aa,bb],None,full))
        def crossing(full,other):
            # The full-score route can switch onto the terminal route
            # at any common internal off-prefix vertex.
            record(full,other)
            for x in set(trim(full))&set(other):
                new=join(full,other,x)
                assert value(new)>=T
                record(base,new)
        for a in pairs:
            (_,k),(j,_) = a
            if k<h:
                alt=replace(0,k)
                if value(alt)==L:crossing(alt,detour[j,h+1][0])
        if M==4 and len(pairs)==1 and pairs[0][0]==(0,h) and inside[0]==1:
            _,b,c,_=inside
            assert (1,c) in work and (0,b) in work
            K,J=replace(0,b),replace(1,c)
            D=detour[b,h+1][0]
            if value(K)==value(J)==L:
                alt=join(K,D,P[b])
                record(J,alt)
                for x in set(trim(J)) & set(alt):
                    if x in K[:K.index(P[b])]:crossing(join(K,J,x),D)
                    else:crossing(K,trim(join(J,D,x)))
        Q,routes,discount,main=min(candidates,key=lambda c:len(c[0]))
    assert len(Q)<=limit,(T,h,alpha,paths,L,Q,limit,ranked,g)
    if details:return dict(main=main,planned=routes,asked=sorted(Q),special=discount,
        prefix_length=h,projection=paths,covers=colors,costs=[len(c[0]) for c in candidates],
        original=base,distinct_source_gains=ranked)
    return Q

def jump_example(T,j):
    assert 2<=j<T
    g=[{i+1:1} for i in range(2*T-2)]+[{}]
    for fork in (1,j):
        pos=fork-1
        for _ in range(T-1):
            w=len(g)
            g[pos][w]=1
            g.append({})
            pos=w
    g.append({0:1,j-1:1,T-1:1})
    return g

def check_jump():
    from two import exact
    rows=[]
    for T in list(range(3,16))+[20,21,24,30]:
        for j in sorted({2,(T+1)//2,T-1}):
            g=jump_example(T,j)
            L=2*T-1
            assert offline(g,2)==(L,T)
            z=exact(g,T,L,static_only=True)
            val=T-1+min(T+j-3,2*T-j-2)
            assert val==z['cost'],(T,j,val,z['cost'])
            pack=screen(g,T,True)
            _,fixed,clear,_,count=build(g,2,T,L)
            assert fixed(pack['asked']) and fixed(z['chosen'])
            clear()
            if j==(T+1)//2:
                assert val==(5*T-7)//2==len(pack['asked'])
                if T==20:
                    (OUT/'jump_T20.json').write_text(json.dumps(
                        dict(T=T,j=j,L=L,chain_start_id=0,source_id=len(g)-1,
                        arcs=g,certificate=pack,exact=val),indent=2)+'\n',encoding='utf8')
            rows.append((T,j,L,len(g)-1,count,z['cost'],len(pack['asked']),(5*T-7)//2))
    with (OUT/'jump.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('T j L vertices worlds exact_cost planned worst_joint'.split());w.writerows(rows)
    print('jump',len(rows),sum(z[4] for z in rows),flush=True)
    rows=[]
    for T in range(7,25):
        n=(T-3)//2;m=T-3-n
        mod,[layer]=modules([(n,m)],a=1)
        assert certify_instance(mod)[1]==T+2
        assert offline(mod.graph,2)==(T+2,T)
        _,fixed,clear,_,count=build(mod.graph,2,T,T+2)
        z=exact(mod.graph,T,T+2,static_only=True)
        assert z['cost']==(5*T-9)//2
        Q=joint_list(layer,n,m,1)
        assert fixed(Q)
        pack=screen(mod.graph,T,True)
        assert pack['distinct_source_gains'] and len(pack['asked'])==z['cost'] and fixed(pack['asked'])
        clear()
        if T==20:
            (OUT/'strict_T20.json').write_text(json.dumps(dict(profile=mod.render(),
               T=T,L=T+2,formula_list=[mod.names[i] for i in sorted(Q)],certificate=pack),indent=2)+'\n',encoding='utf8')
        rows.append((T,n,m,T+2,mod.n,count,z['cost'],len(pack['asked']),(5*T-9)//2))
    with (OUT/'strict.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('T n m L students worlds_no_dummy exact_cost planned worst_joint'.split());w.writerows(rows)
    print('strict',len(rows),sum(z[5] for z in rows),flush=True)

def modules(params,a=2):
    assert a in (1,2)
    # U,V,W,X,Y for the five successive main chains. A,B,C,D are private
    # bypasses. Each letter is also a single entry into a supervisor group.
    names=[];prefs=[];caps={'H':1};owner={'p':'H','dummy':'H'}
    by_group={'H':[]};T=[];last='H'
    for h,(n,m) in enumerate(params):
        assert n>=1 and m>=1
        stage={}
        def chain(letter,length,start,end):
            xs=[]
            for j in range(length):
                group=end if j+1==length else f'{h}{letter}.{j}'
                if group not in caps:
                    caps[group]=0;by_group[group]=[];owner['I'+group]=group
                i=len(names);nm=f'{h}{letter}{j+1}';xs.append(i)
                old='P'+nm;owner[old]=group;names.append(nm)
                prefs.append(['p' if start=='H' else 'I'+start,old])
                caps[group]+=1;by_group[group].append(i)
                start=group
            stage[letter]=xs
        u,v,w,x,y=[str(h)+c for c in 'uvwxy']
        chain('U',a,last,u)
        chain('V',n,u,v)
        chain('W',1,v,w)
        chain('X',m,w,x)
        chain('Y',3,x,y)
        chain('A',n+a-1,last,v)
        chain('B',m+2,w,y)
        chain('C',n+m+a,last,x)
        chain('D',n+m+3,u,y)
        T.append(stage);last=y
    names.append('dummy');prefs.append(['dummy'])
    g=[{} for _ in range(len(names)+1)]
    for i,ps in enumerate(prefs[:-1]):
        d=owner[ps[0]]
        for v in ([len(names)] if d=='H' else by_group[d]):g[v][i]=1
    mod=Model(names,g,prefs,owner,caps,{})
    assert Counter(owner[ps[-1]] for ps in prefs)==caps
    return mod,T

def lower(params,joint=False):
    losses=sorted([n+m+1 for n,m in params],reverse=True)
    off=sum(n+m+1+min(n,m) for n,m in params)
    return off+sum(losses[0 if joint else 2:])

def audit_module(params):
    mod,stages=modules(params)
    L=sum(n+m+6 for n,m in params);T=L-2
    prefix,N=certify_instance(mod)
    assert N==L
    # Inspect every full module path and test the forced detour conditions.
    for (n,m),layer in zip(params,stages):
        U=layer['U'][0];W=layer['W'][0];Y=layer['Y'][0]
        letters=('UVWXY','UVWB','UD','AWXY','AWB','CY')
        routes={w:sum([layer[x] for x in w],[]) for w in letters}
        for w,path in routes.items():
            assert len(path)==n+m+6-sum(x in 'ABCD' for x in w)
            assert all(v in mod.graph[u] for u,v in zip(path,path[1:]))
            if U not in path:assert set(w)&set('AC')
            if W not in path:assert set(w)&set('CD')
            if Y not in path:assert set(w)&set('BD')
        assert all(not set(routes[u]) & set(routes[v]) for u,v in combinations(('UD','AWB','CY'),2))
        assert all(all(len(mod.graph[i])==1 for i in layer[c][:-1]) for c in layer)
        assert all(len(mod.graph[layer[c][-1]])==1 for c in ('V','X'))
        # Interior positions still necessary before the earliest possible stop.
        for c,tail in dict(A=n,B=m,C=n+m+1,D=n+m+1).items():
            for w,path in routes.items():
                if c not in w:continue
                assert all(i in path[:n+m+4] for i in layer[c][1:tail+1])
    assert offline(mod.graph,2)==(L,T)
    result=screen(mod.graph,T,True)
    assert lower(params)<=lower(params,True)<=len(result['asked'])
    if result['special'] is not None:
        _,fixed,clear,*_=build(mod.graph,2,T,L)
        assert fixed(result['asked']);clear()
    count=0
    # Simulate the actual offers with the first viable route's prefix.
    for j in range(3):
        for refuse in combinations(range(mod.n),j):
            decisions=set(refuse)&set(result['asked']);count+=1
            if result['special'] is not None:continue
            for path in result['planned']:
                if set(path)&decisions:continue
                if path[0] in refuse:
                    decisions.add(path[0]);continue
                assert not set(path)&set(refuse) and len(path)>=T
                if j==0:assert list(path)==list(result['main'][:T]) and len(result['main'])==L
                break
            else:
                assert len(decisions)==2
                # At this branch the input is known. offline() has verified
                # that a successful path exists for this exact pair.
    if len(params)==1 and params[0]==(3,4):
        (OUT/'five_halves_profile.json').write_text(json.dumps(dict(profile=mod.render(),certificate=result),indent=2)+'\n',encoding='utf8')
    return [len(params),str(params),L,T,mod.n,prefix,count,lower(params),lower(params,True),
            len(result['asked']),(5*T-9)//2]

def tests():
    data=[]
    def test(g,k):
        L,r=offline(g,2)
        if not r:return
        for T in range(1,r+1):
            Q=screen(g,T)
            _,fixed,clear,*_=build(g,2,T,L)
            assert fixed(Q)
            clear()
            data.append((k,T,len(Q)))
    for n in (3,4,5):
        pairs=list(combinations(range(n),2))
        for m in range(2**len(pairs)):
            g=[{} for _ in range(n)]+[dict.fromkeys(range(n),1)]
            for j,(a,b) in enumerate(pairs):
                if m>>j&1:g[a][b]=1
            test(g,'unit')
    rng=Random(183956)
    for n in (6,9,12,15,18):
        for _ in range(180):
            g=[{} for _ in range(n+1)]
            for i,j in combinations(range(n),2):
                if rng.random()<.34:g[i][j]=rng.randint(1,7)
            for i in range(n):
                if rng.random()<.73:g[n][i]=rng.randint(1,5)
            test(g,'weighted')
    return [(k,sum(row[0]==k for row in data),max(z for j,t,z in data if k==j),
             max(round(z/(t-1),6) for j,t,z in data if k==j and t>1))
            for k in ('unit','weighted')]

def joint_list(d,n,m,a=2):
    U,V,W,X,Y,A,B,C,D=(d[c] for c in 'UVWXYABCD')
    base=U[1:]+V[1:]+W+X[1:]+Y[:2]
    if n<=m:
        # A and D. The reserve at U_2 uses a known first vertex of D.
        extra=A[1:]+D[:-1]+X[:1]
    else:
        # C and B. The reserve at W uses a known first vertex of B.
        extra=C[1:]+B[:-1]+V[:1]
    Q=set(base+extra)
    assert len(Q)==2*(n+m+a)+1+min(n,m)
    return Q

def check_exact():
    from two import exact
    rows=[]
    for n,m in [(1,1),(1,4),(4,1),(2,3),(3,2),(3,4),(8,8),(8,10),(10,8),(12,12)]:
        mod,[stage]=modules([(n,m)])
        L=n+m+6;T=L-2
        Q=joint_list(stage,n,m)
        payload=dict(profile=mod.render(),T=T,L=L)
        ans=[]
        for nom in (0,L):
            z=exact(mod.graph,T,nom,static_only=True)
            _,fixed,clear,nodes,count=build(mod.graph,2,T,nom)
            assert fixed(z['chosen'])
            if nom:
                assert fixed(Q) and len(Q)==z['cost']
                payload['joint_formula_list']=[mod.names[x] for x in sorted(Q)]
            payload['joint' if nom else 'floor']=dict(verified_list=[mod.names[x] for x in z['chosen']],
                cost=z['cost'],unions=z['states'],root=z['root_size'])
            clear()
            ans.append(z['cost'])
        if n==m==8:
            (OUT/'five_halves_T20.json').write_text(json.dumps(payload,indent=2)+'\n',encoding='utf8')
        rows.append([n,m,T,L,mod.n,count,*ans,2*(T-1),(5*T-9)//2])
        print('exact module',rows[-1],flush=True)
    with (OUT/'five_halves_exact.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('n m T L students worlds_no_dummy floor joint two_rows bound'.split())
        w.writerows(rows)

def run():
    OUT.mkdir(exist_ok=True)
    check_exact()
    check_jump()
    rows=[]
    for params in [[(1,1)],[(3,4)],[(8,8)],[(10,15)],[(1,1),(1,2)],
                   [(2,3)]*2,[(1,1)]*3,[(2,3)]*3,[(4,4)]*3,[(2,3)]*4]:
        row=audit_module(params);print('module',row,flush=True);rows.append(row)
    with (OUT/'five_halves.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f)
        w.writerow('stages params L T students prefixes worlds floor_lb joint_lb planned upper'.split())
        w.writerows(rows)
    s=tests()
    with (OUT/'five_halves_tests.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f);w.writerow('graphs cases largest_list max_ratio_vs_T_minus_one'.split())
        w.writerows(s)
    print(s,flush=True)
if __name__=='__main__':run()
