"""Three pairs of actual optimal drawings for the remaining congruence classes.
The screen locates candidates only. The drawings are checked independently.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from estuary_examples import look
from lean_banks import opt_order
from lean_junctions import from_record,shelling,match_exit,tables,digit9
from side_twins import screen,measures,ledger,area,change,key,restore,display,DATA
from side_signs import sides,tree


def discover(k,i,T):
    bound=512 if (k,i)==(17,'A') else 24
    S=look(T,bound,1 if k==24 else None)
    assert S
    if k!=24:S=restore(key(S))
    t,b=((5,1) if i=='A' else (0,0)) if k==17 else (2,1)
    cells=change(S,t,b)
    L=shelling(set(cells))
    pm,_=match_exit(L)
    _,_,view=tables(L,matching=pm,pack=digit9)
    return dict(k=k,id=i,cells=sorted(cells),sequence=opt_order(*view))


def audit(rec,T,exe):
    k,_,A,sizes,_,bins,dag,_,core,_,_,j,mask=from_record(rec)
    x,y=max(A)
    Z=tree(A)
    H=Z['terminals']
    I=Z['incidences']
    R=Z['regions']
    assert len(H)==2*k and all(len(X) in (2,4) for X in H)
    assert sorted(map(len,R))==sorted(area(u) for u in ledger(T)[0])
    values=sorted((len(U),max(A) in U) for _,X,p,U in sides(A) if max(A) not in X)
    ends=[(X,p,len(U)) for _,X,p,U in sides(A) if max(A) in X]
    assert ends==[({(x,y),(x,y-1)},(x-1,y),2)]
    assert sorted([2]+[v for v,_ in values])==list(measures(T))
    degree=Counter(e['region'] for e in I if len(H[e['terminal']])>2)
    root=next(r for r,C in enumerate(R) if (x-1,y) in C)
    assert degree[root]==1
    four=sum(len(C) for r,C in enumerate(R) if degree[r]==4)
    assert four==((5 if k==17 else 10) if rec['id']=='A' else 0)
    assert not any(e['weight']<0 for e in I)
    if exe:
        pattern=sorted(0 if len(a)==5 else len(v) for a,v in core)
        p=subprocess.run([str(exe.resolve()),str(len(A)),str(k),' '.join(map(str,pattern))],
                         input=key(set(A)),capture_output=True,check=True)
        v,e,m,s,t,minimum,total,at,triple,negative=map(int,p.stdout.split())
        assert v==2*sizes[1] and v-e+len(A)==1 and m==sizes[2]
        assert (s,t,minimum,triple,negative)==(k,k,k,0,0)
        assert (total,at)==(sum(bins),bins[k])
    return dict(k=k,id=rec['id'],cells=len(A),skeleton=display(T),four=four,
                regions=sorted(map(len,R)),exit=max(A),tags=values,spectrum=bins,
                maxima=sum(bins),atMinimum=bins[k],rows=len(dag),maskedRows=len(mask),output=j)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exe',type=Path)
    p.add_argument('--find',action='store_true',help='regenerate the six drawings and pivots')
    p.add_argument('--write',action='store_true',help='write the summary')
    a=p.parse_args()
    source=json.loads((DATA/'offshore.json').read_text('utf8'))
    checks=[]
    for k in (17,24,27):
        _,groups=screen(k)
        first=groups[int(k==24)][1]
        for i,T in zip('AB',first,strict=True):
            r=source[len(checks)]
            assert (r['k'],r['id'])==(k,i)
            if a.find:
                w=discover(k,i,T)
                assert json.loads(json.dumps(w))==r,(k,i)
            checks.append(audit(r,T,a.exe))
        u,v=checks[-2:]
        assert u['tags']==v['tags'] and u['four']!=v['four']
        print(k,u['four'],v['four'],u['maxima'],v['maxima'],flush=True)
    assert len(source)==len(checks)==6
    f=DATA/'offshore_checks.json'
    s=json.dumps(checks,sort_keys=True,separators=(',',':'))+'\n'
    if a.write:f.write_text(s,encoding='utf8',newline='\n')
    assert f.read_text('utf8')==s


if __name__=='__main__':
    main()
