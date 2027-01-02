"""Reconcile individual records with a fresh reconstruction of the covering.
Run AFTER the seven direct jobs and three interval grid jobs in verify.py.
Does not replace running those jobs.
"""
from pathlib import Path
from collections import defaultdict
from itertools import chain
from window_coverage import (tasks, lower,ends,core,upper_charts,charts,
 count,short_count,cell_count,F,byP)
def records(name):
    text=(Path(__file__).with_name("verification")/("check_window_"+name+".txt")).read_text(encoding="utf-8")
    rows=text.strip().splitlines()
    assert rows[-1].startswith("PASS "+name+" ") and all(
        s not in text for s in ("FAIL","diagnostic","Traceback"))
    return rows[:-1],rows[-1].split()
def direct():
    table=defaultdict(dict)
    for name,p,P,L,K,b,cap,low,d in tasks():
        end=1
        while low*F(b+1,b)**end<cap:end+=1
        if name in ("peak","top"):
            key=(p,P)
            W=next(x for x in byP if byP[x][4]+1==cap*100000)
            key=key+(W,)
            cells=count(p,K,L)*end
        else:
            key=(p,L,K,end)
            cells=(short_count(K) if name=="short" else cell_count(p,K,L))*end
            if name=="middle":cells-=count(p,160,101)
            if name=="shoulder":cells-=count(p,K,161)
        assert key not in table[name]
        table[name][key]=cells
    total=blocks=contacts=holes=0
    real=set()
    for name,want in sorted(table.items()):
        rows,footer=records(name)
        actual={};n=0
        for line in rows:
            a=line.split()
            if name in ("peak","top"):
                assert a[3::10]==["segments"] and a[5:7]==["integer","checks"] and a[8]=="contacts"
                p,P,W=key=tuple(map(int,a[:3]))
                c=int(a[4]);q=int(a[7]);s=int(a[9])
                assert q>=s and s==int(P==W and p==byP[P][1])
                if s:
                    assert P not in real
                    real.add(P)
                n+=s
                holes+=q
            else:
                assert a[0]=="p" and a[2]=="k" and a[5:7]==["idx","0"] and a[8]=="trials"
                key=tuple(int(a[j]) for j in (1,3,4,7));c=int(a[9])
                assert a[10:15]==["bad","0","tight","0","success"] and sum(map(int,a[15:]))==c
            assert c>0 and key not in actual
            actual[key]=c
        assert actual==want,(name,len(actual),len(want))
        subtotal=sum(actual.values())
        assert int(footer[footer.index("segments")-1])==subtotal
        total+=subtotal;blocks+=len(actual);contacts+=n
        print("PASS",name,len(rows),"groups",subtotal,"segments",n,"contacts")
    assert real==set(range(35,2623)) and contacts==2588
    assert (total,blocks)==(502224706110,3032)
    print("PASS",total,"segments in",blocks,"groups;",holes,"integer checks;",contacts,"finite contacts")
def intervals():
    for name,source in [("high",chain(lower(),ends(),core(),upper_charts())),("bridge",charts())]:
        want={" ".join(map(str,(*t[:7],-1,*t[7:]))) for t in source}
        rows,footer=records(name);sums=[0]*4
        for line in rows:
            key,r=line.split(" | ")
            want.remove(key)
            a=r.split()
            assert a[0]=="PASS" and a[-2]=="worst" and F(a[-1])>0
            alln=[int(a[a.index(w)+1]) for w in ("calls","leaves","nodes","skip")]
            assert alln[0]>=alln[1]>0 and alln[2]>=256*alln[1] and alln[3]>=0
            sums=[x+y for x,y in zip(sums,alln)]
        assert not want and sums==list(map(int,footer[-4:]))
        print("PASS",name,len(rows),"charts",*sums)
    rows,footer=records("grid")
    cells=[tuple(map(int,row.split()[1::2])) for row in rows]
    assert sorted(k for k,*_ in cells)==list(range(12,96))
    assert all(min(c)>0 for c in cells)
    assert sum(c[-1] for c in cells)==int(footer[-1])==49402820
    print("PASS grid 12..95",footer[-1],"leaves")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    intervals()
    direct()
