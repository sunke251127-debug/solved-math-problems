"""Check every single choice at an ordered socket of the central clip.

Identical lists are shared.  In the presence of an exchange the target list
is explicitly permuted, so that the involution acts by swapping the indices.
"""
from lean_capes import (start, check, save, stock, model, basis, setting, stages, place_name,
                       arm_mark, points, seat, port, bump, turn, closed, arr)
from lean_long_frames import mask


def emit(name,out):
    save('lean_cape_trays',name,out)


def dimensions(label):
    return {'6':(3,22,5),'P8':(4,31,7),'P10':(5,40,9)}[label]


def panel(H,C,s,name,label,seq):
    rows=stock(label)
    ref='add'+label
    f,n,m=dimensions(label)
    R=[p for p in C if p not in port(*s)]
    hit=[bump(R,turn(x,s)) for x in rows]
    assert set(seq)=={i for i,r in enumerate(hit) if not r} and len(seq)==len(set(seq))
    X=[turn(rows[i],s) for i in seq]
    marks=[v or f'.save {seq.index(i)}' for i,v in enumerate(hit)]
    mods=set(arm_mark(label,d)[0] for d in seq)
    out=[f'namespace {name}',f'def site : Seat := {seat(s)}',
         f'def trace : List Mark := {arr(marks)}','']
    if not seq:
        out += [f'theorem denied : Accepts {H} site {ref} [] :=',
                '  accepts_of trace (by decide +kernel)','']
    else:
        out += ['def panes : List Panel := [',
                '  '+',\n  '.join('⟨'+points(x)+f',{i},{mask(x)},{mask(closed(x))}⟩'
                           for i,x in enumerate(X))+']','']
        p=f'Equipped.nil site {f} {m}'
        for i,d in reversed(list(enumerate(seq))):
            x=X[i]
            p=(f'Equipped.add (s:=site) (D:={ref}row{d}) (i:={i}) '
               f'(u:={mask(x)}) (v:={mask(closed(x))})\n    {arm_mark(label,d)[1]} (\n    {p})')
        out += [f'theorem allow : Equipped site {f} {m} panes :=','  '+p,'',
                f'theorem good : Cart {H} site {ref} {f} {n} {m} panes := by',
                '  refine make_cart allow ?_ ?_ ?_ trace ?_',
                '  all_goals decide +kernel','']
    return mods,out+[f'end {name}',''],X


def drawer(a,j):
    C,S,G,pairs=setting(a,j)
    H=basis(a,j)
    _,_,l,r,_=model(a)
    rows={}
    for k,(u,v,A,B,ex) in enumerate(stages(a,j)):
        for t,P,label in [(u,A,l),(v,B,r)]:
            if (not A or not B) and P:
                continue
            key=t,tuple(P),label
            if key not in rows:
                name=f'Isle{a}c{j}s{len(rows)}'
                rows[key]=name,panel(H,C,S[t],name,label,P)
    names=[]
    body=[]
    mods=set()
    strips={}
    items=list(rows.items())
    w=0
    for i,(key,(name,(req,b,X))) in enumerate(items):
        body+=b
        mods.update(req)
        strips[key]=(name,X)
        w+=max(1,len(X))
        if i+1==len(items) or w>=40:
            n=f'Isle{a}c{j}b{len(names)}'
            names.append(n)
            emit(n,start(place_name(a,j),*sorted(mods))+body)
            body=[]
            mods=set()
            w=0
    return names,strips


def main():
    for j in range(len(model(4)[4])):
        drawer(4,j)


if __name__=='__main__':
    check(main)
