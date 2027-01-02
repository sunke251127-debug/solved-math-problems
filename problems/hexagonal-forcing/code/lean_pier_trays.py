"""Oriented lists for the unequal two-leaf trees, split by attachment site."""
from lean_capes import (start, check, save, model, stock, setting, stages, place_name,
                       basis, arm_mark, points, seat, port, bump, turn, closed, arr)
from lean_cape_trays import dimensions
from lean_long_frames import mask
from lean_cape_pages import combine


def emit(name,out):
    save('lean_pier_trays',name,out)


def segment(H,s,name,label,ids,X,offset):
    ref='add'+label
    f,n,m=dimensions(label)
    out=[f'namespace {name}',f'def site : Seat := {seat(s)}',
         'def panes : List Panel := [',
         '  '+',\n  '.join('⟨'+points(x)+f',{i},{mask(x)},{mask(closed(x))}⟩'
                   for i,x in enumerate(X,offset))+']','']
    p=f'Equipped.nil site {f} {m}'
    for i,d in reversed(list(enumerate(ids))):
        x=X[i]
        p=(f'Equipped.add (s:=site) (D:={ref}row{d}) (i:={offset+i}) '
           f'(u:={mask(x)}) (v:={mask(closed(x))})\n    {arm_mark(label,d)[1]} (\n    {p})')
    out += [f'theorem allow : Equipped site {f} {m} panes :=','  '+p,'',
            f'theorem part : Pack {H} site {f} {n} {m} panes := by',
            '  exact ⟨allow,by decide +kernel⟩','',f'end {name}','']
    return set(arm_mark(label,d)[0] for d in ids),out


def panel(a,j,t,label,seq):
    C,S,G,pairs=setting(a,j)
    s=S[t]
    H=basis(a,j)
    mo=place_name(a,j)
    name=f'Quay{a}c{j}s{t}a{label}'
    rows=stock(label)
    ref='add'+label
    f,n,m=dimensions(label)
    R=[p for p in C if p not in port(*s)]
    hit=[bump(R,turn(x,s)) for x in rows]
    assert set(seq)=={i for i,r in enumerate(hit) if not r} and len(seq)==len(set(seq))
    X=[turn(rows[i],s) for i in seq]
    marks=[v or f'.save {seq.index(i)}' for i,v in enumerate(hit)]
    size=26 if label=='P10' else (10 if a==2 else 34)
    pieces=[]
    parts=[]
    libs={mo,'PierPack'}
    if not seq and label=='P10':
        libs.add('TailsP10')
    inline=[]
    for b in range(0,len(seq),size):
        key=name+'r'+str(b)
        parts.append(key)
        req,out=segment(H,s,key,label,seq[b:b+size],X[b:b+size],b)
        if len(seq)<=size:
            inline=out
            libs.update(req)
        else:
            emit(key,start(mo,'PierPack',*sorted(req))+out)
            libs.add(key)
        pieces.append((key,b,min(b+size,len(seq))))
    out=start(*sorted(libs))+inline
    out += [f'namespace {name}',f'def site : Seat := {seat(s)}',
            f'def trace : List Mark := {arr(marks)}','']
    if not seq:
        out += [f'theorem denied : Accepts {H} site {ref} [] :=','  accepts_of trace (by decide +kernel)','']
    else:
        out += ['def panes := '+' ++ '.join(k+'.panes' for k in parts),'',
                f'theorem ready : Pack {H} site {f} {n} {m} panes :=',
                '  '+combine([k+'.part' for k in parts],'Pack.add'),'',
                f'theorem accepted : Accepts {H} site {ref} panes :=',
                '  accepts_of trace (by decide +kernel)','',
                f'theorem good : Cart {H} site {ref} {f} {n} {m} panes :=',
                '  ready.checked accepted (by decide +kernel) (by decide +kernel)','']
    emit(name,out+[f'end {name}'])
    return name,X,pieces


def dock(a,j):
    _,_,l,r,_=model(a)
    rows={}
    for u,v,A,B,g in stages(a,j):
        assert g is None
        for t,P,label in [(u,A,l),(v,B,r)]:
            if (not A or not B) and P:
                continue
            key=t,label
            if key not in rows:
                rows[key]=panel(a,j,t,label,P)
    return rows


def main():
    for a in (2,3,5):
        for j in range(len(model(a)[4])):
            dock(a,j)


if __name__=='__main__':
    check(main)
