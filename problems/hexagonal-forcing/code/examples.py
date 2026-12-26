"""Extract the 75- and 84-face branching witnesses. Regenerate every number
from the raw coordinates. The C++ code enumerates all upper sets in the
full implication DAG. The Python code independently extends each local state.
"""
from pathlib import Path
import argparse,json
from lattice import ROOT,Poset,enc,near
from blockcheck import inspect
from cuts import certificate,sharp_data
from verifycat import evaluate

def inspect_example(k,name,row,exe):
    p=ROOT/'data'/'trees'/name
    S=inspect(p,row)
    P=Poset(S)
    check=certificate(P,check=True)
    sharp_data(P,k,check)
    assert not any(near(v)<=S for v in S)
    triple,=[t for t in P.inter if len(P.inter[t])==6]
    weights=sorted(d['incidence'][triple] for d in check['regions'] if triple in d['incidence'])
    assert weights==([0,0,1] if k==9 else [-1,1,1])
    results=list(evaluate(exe,(enc(S)+'\n').encode()))
    (h,v,e,b,s,t,f,total,hist,_),=results
    assert v==len(P.g) and e==sum(map(len,P.g.values()))//2
    assert b==P.n and s==t==f==k and h==len(S)
    # The explicit matched pairs and directed edges are included for inspection.
    parts=[dict(index=t,kind=('source' if t in P.sources else 'sink'),
            cells=enc(P.inter[t]),contacts=enc(P.touch[t])) for t in sorted(P.terminals)]
    for C,d in zip(P.other,check['regions']):d['cells']=enc(C)
    print('witness',k,'h',h,'V',v,'E',e,'id',triple,'weights',weights,
          'all',total,'minimizers',hist[k],flush=True)
    return dict(name=name,row=row,k=k,h=h,vertices=v,edges=e,cells=enc(S),
           matched=[[u,P.mate[u],P.block[u]] for u in sorted(P.mate)],
           components=P.n,arcs=sorted(P.arc),terminals=parts,
           triple=triple,weights=weights,local=check,number=total,spectrum=hist)

def run(exe,write=False):
    items=[inspect_example(9,'k9_F-F-2-6-6.bin.gz',1,exe),
           inspect_example(10,'k10_F-2-6-6-6.bin.gz',88886,exe)]
    file=ROOT/'data'/'branches.json'
    content=json.dumps(items,indent=2)+'\n'
    if write:file.write_text(content,encoding='utf8')
    else:assert file.read_text(encoding='utf8')==content
    print('branch examples PASS')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exe',type=Path,required=True,help='executable built from graphcheck.cpp')
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    run(a.exe,a.write)
