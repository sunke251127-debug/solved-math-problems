"""Generate sound and complete tests for any set of possible orders."""
from functools import lru_cache
from lean_centre12 import OUTPUT,check
from lean_ledgers import emit,vec,seq
from order_subsets import orders,rows,cover,edges,file,json


def make(name,deps,space,body):
    name='Orchard'+name
    space='Orchard'+('.'+space if space else '')
    outer=(f'namespace {space}\nopen Estuary Estuary.Lagoon Canopy Canopy.Recovery Sections\n'
           'set_option maxRecDepth 29000\n\n')
    emit(name,deps,outer+body.strip()+f'\n\nend {space}',78000000)
    OUTPUT[name]=OUTPUT[name].replace('lean_ledgers.py','lean_order_subsets.py')
    return name


@lru_cache(None)
def pairs(known,ks,d):
    es=cover(known,ks,d)
    a=[rows(k) for k in ks]
    proof=edges(a if known else [sum(a,[])])
    return seq((f'({vec(proof[x][0])},{vec(proof[x][1])},{vec(sorted(x))})' for x in es),',\n     ')


def parts(known,tag,b,d,lower,upper):
    deps=[]
    entry=[]
    for idx,ls in enumerate((lower,upper)):
        k=('low','high')[idx]
        t=('Blocker','Choice')[idx]
        verify=f'Accept {b} atlasAt domain {d}' if idx else f'Reject {b} atlasAt {d}'
        limit=10 if idx else 15
        if not known and d==6 and not idx:limit=4
        batches=[ls[i:i+limit] for i in range(0,len(ls),limit)]
        names=[]
        proof=[]
        for i,r in enumerate(batches):
            body=seq(r,',\n   ')
            var=f'{k}{i}'
            names.append(var)
            code='decide +kernel'
            if len(r)>1:
                code=(f'intro z h\n  simp only [{var},List.mem_cons,List.not_mem_nil,or_false] at h\n'
                      '  rcases h with '+'|'.join('rfl' for _ in r)+'\n  all_goals decide +kernel')
            src=f"""
def {var} : List {t} :=
  {body}

theorem check_{var} : ∀ z ∈ {var}, {verify} z := by
  {code}
"""
            if len(batches)>1:
                deps.append(make(tag+k.title()+str(i),['OrchardCheck','CanopyLibrary'],tag,src))
            else:
                entry.append(src)
            proof.append(f'exact check_{var} z h')
        combine=f'exact check_{names[0]}' if len(names)==1 else (
            f'intro z h\n  simp only [{k},List.mem_append] at h\n'
            '  rcases h with '+'|'.join('h' for _ in names)+'\n  · '+'\n  · '.join(proof))
        # Right association agrees with the pattern in the disjunction.
        code=names[-1]
        for w in reversed(names[:-1]):code=w+' ++ ('+code+')'
        entry.append(f"""
def {k} : List {t} := {code}

theorem check_{k} : ∀ z ∈ {k}, {verify} z := by
  {combine}
""")
    return deps or ['OrchardCheck','CanopyLibrary'],'\n'.join(entry)


def layer(known,v):
    b=str(known).lower()
    d=v['budget']
    tag=('Label' if known else 'Hidden')+str(d)
    lower=[f'({vec(ks)},{pairs(known,tuple(ks),d)})' for ks in v['obstructions']]
    upper=[f'({vec(k for k in orders if k not in ks)},{vec(r)})' for ks,r in v['menus']]
    deps,pages=parts(known,tag,b,d,lower,upper)
    M=2 if known else 6
    return make(tag,deps,tag,pages+f"""
def blocked : Tests := low.map Prod.fst

theorem short : Small blocked {M} := by decide +kernel

theorem dual : branch 16 (low.map Prod.fst) (high.map Prod.fst)=true := by decide +kernel

theorem solve (a : Survey atlasAt domain) (S : Set ℕ) (h : Admitted S) :
    Budget {b} S {d} ↔ Avoid S blocked :=
  criterion a check_low check_high dual h
""")


def main():
    data=json.loads(file.read_text('utf8'))
    for k,V in data.items():
        for v in V:layer(k=='labelled',v)


if __name__=='__main__':
    check(main)
