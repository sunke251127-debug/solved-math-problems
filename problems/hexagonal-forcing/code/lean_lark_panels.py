"""Oriented placements of the long right branch for rows 8, 9 and 18.
A single ordered family of 13 groups covers the entire candidate list.
The expensive charges are imported for a used branch only.
"""
from functools import cache
from nine_frames import spec,port
from lean_lark import far,slices,placed,group,plus,combine,centres,turn,bump
from lean_capes import start,save,check,points,seat,arr,closed
from lean_long_frames import mask
from lean_trio import base,stem,mesh,triples,arms,rack


def modulus(X):
    keys=[sum((x+43*y)**3 for x,y in V) for V in X]
    n=len(keys)
    assert n==len(set(keys))
    # One bit per residue. The kernel verifies that none is used twice.
    m=max(n,n*n//15,3)|1
    while True:
        if len(set(z % m for z in keys))==n:
            return m
        m+=2


def emit(n,out):
    save('lean_lark_panels',n,out)


def kind(tag):
    return 15 if tag=='FS' else 17


def heads(tag):
    return range(len(centres(5 if tag=='FS' else 6)))


def sites(tag,j):
    return sorted(set(v for _,v in spec(tag,j)[2]))


def module(tag,j,v):
    return f'Lark{tag}{j}v{v}'


@cache
def coords(tag,j,v):
    C,S,_=spec(tag,j)
    s=S[v]
    R=[p for p in C if p not in port(*s)]
    K,panes,_=placed(tag,j,v,'L4')
    ids=dict(zip(K,panes))
    assert len(ids)==len(K)
    Z=far()
    pieces=[]
    for _,c,_ in slices():
        inc=[d for d in c if d in ids]
        marks=[]
        for d in c:
            if d in ids:
                marks.append(f'.save {inc.index(d)}')
            else:
                code=bump(R,turn(Z[d],s))
                assert code,(tag,j,v,d)
                marks.append(code)
        pieces.append((inc,[ids[d] for d in inc],marks))
    assert sum(len(b) for b,_,_ in pieces)==len(ids)
    assert len({sum((a+43*b)**3 for a,b in x) for x in panes})==len(ids)
    return pieces


def task(tag,j,v,h):
    return module(tag,j,v)+f's{h}'


def chunk(tag,j,v,h):
    b=kind(tag)
    H=base(b,j)
    s=spec(tag,j)[1][v]
    name=task(tag,j,v,h)
    I,X,R=coords(tag,j,v)[h]
    mods=sorted({f'LarkProof{group(d)}' for d in I})
    out=start('LarkTray',f'LarkSupply{h}',mesh(b,j),*mods)
    out += [f'namespace {name}','open Saddle.Gauge.Heron',
            f'def site : Seat := {seat(s)}',
            f'def trace : List Mark := {arr(R)}','',
            'def panes : List Panel := [',
            '  '+',\n  '.join(f'⟨turned site addG8row{d},{d},{mask(x)},{mask(closed(x))}⟩'
                                  for d,x in zip(I,X))+']','']
    out+=['theorem credit : Bonus site panes := by']
    out+=[f'  refine Bonus.add tallG8x{d} ?_' for d in I]
    out+=['  exact Bonus.nil _','',
          f'theorem checked : Heron.Sheet {H} site groupG8x{h} panes := by',
          '  apply Heron.Sheet.make credit',
          '  · decide +kernel','  exact accepts_of trace (by decide +kernel)','',
          f'end {name}']
    emit(name,out)
    return name


def finish(tag,j,v):
    b=kind(tag)
    H=base(b,j)
    s=spec(tag,j)[1][v]
    name=module(tag,j,v)
    salt=modulus([x for _,X,_ in coords(tag,j,v) for x in X])
    mods=[chunk(tag,j,v,h) for h in range(len(slices()))]
    out=start('TailsG8','PanelKeys',*mods)
    out += [f'namespace {name}','open Saddle.Gauge.Heron',
            f'def site : Seat := {seat(s)}',
            'def panes := '+plus(n+'.panes' for n in mods),'',
            f'theorem all_rows : Heron.Sheet {H} site addG8 panes :=',
            '  '+combine([n+'.checked' for n in mods],'Heron.Sheet.pair'),'',
            f'theorem verified : Rack {H} site addG8 panes := by',
            '  apply all_rows.rack','  · exact checked_ids (by decide +kernel)',
            f'  exact checked_keys {salt} (by decide +kernel)','',f'end {name}']
    emit(name,out)


def main():
    for tag in ('FS','SF'):
        for j in heads(tag):
            for v in sites(tag,j):
                finish(tag,j,v)


if __name__=='__main__':
    check(main)
