"""At each six-port centre, check all placements of the 27- and 35-cell
extensions. Keep a side witness to distinguish the four tree types.
"""
from lean_cliff_stock import (TYPES, cache, stock, spec, port, turn, usable_ids,
                              bump, tails, used, indices, edges, item, part, right)
from lean_cliff_price import payment
from lean_capes import (start, save, check, seat, arr, pose, points, data,
                       closed, front, dominoes)
from lean_trio import mesh, base
from lean_cape_pages import combine
from lean_long_frames import mask

from lean_wren import receipt, wanted


LABEL={11:(2,6), 25:(7,1), 26:(24,1), 31:(16,1)}


def modulus(X):
    # Mirror Cliff.bit without presupposing injectivity of the encoding.
    keys=[sum(1<<(max(0,x+24)+48*max(0,y+24)) for x,y in V) for V in X]
    n=len(keys)
    assert n==len(set(keys))
    m=max(3,n*n//10,n)|1
    while len({k%m for k in keys})!=n:
        m+=2
    return m


def emit(n,out):
    save("lean_cliff_panels",n,out)


def spot(U,qsize):
    from lean_shores import windows, transform, PAIRS
    A=front|set(U)
    for p in sorted(A):
        todo=set(A)-{p}
        while todo:
            W=[min(todo)]
            todo.remove(W[0])
            for v in W:
                for q in sorted(closed({v})&todo):
                    W.append(q)
                    todo.remove(q)
            if len(W)!=qsize or not set(W)<=set(U):
                continue
            for _,X,B in windows(set(W)|{p}):
                if p not in B:
                    continue
                j,g=transform(X,B)
                M,V=PAIRS[j]
                return points(W[::-1]),str(p).replace(' ',''),f'({points(M)},{points(V)})',pose(g)
    raise AssertionError(U)


def stamp(U,m):
    E,p,w,g=spot(U,m)
    return f'(E:={E}) (p:={p}) (w:={w}) (g:={g})'


def key(t,i):
    return f'CliffTag{t}g{used(t).index(i)//6}'


def tips(t):
    groups={}
    m,f=LABEL[t]
    for i in used(t):
        deps,lines=groups.setdefault(key(t,i),(set(),[]))
        name,pay=payment(t,i)
        deps.add(name)
        U=tails(t)[i]
        u,g=data(U)
        if t==11:
            B=dominoes(front|set(U))
            assert len(B)==6
            rule=f'plain (C:={arr(map(seat,B))})'
        else:
            rule=f'nested {stamp(U,m)}'
        lines += [f'theorem cliff{t}x{i} : Cliff.Tip {item(t,i)} {m} {f} := by',
                  f'  apply Cliff.{rule} {pay}',
                  f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                  '  decide +kernel','']
    for name,(deps,lines) in groups.items():
        emit(name,start('CliffTag',*sorted(deps))+lines)


def locations(j,d):
    return sorted({p[d] for p in spec('SF',j)[2]})


def left(t,j,k):
    return f'CliffLeft{t}c{j}p{k}'


def segment(t,j,k,p):
    return left(t,j,k)+f'b{p}'


def other(j,k):
    return f'CliffRight{j}p{k}'


@cache
def bins(t):
    return [(p,[i for i,(q,_) in enumerate(indices(t)) if q==p]) for p in edges(t)]


@cache
def position(t,j,k):
    C,S,_=spec('SF',j)
    s=S[k]
    A=[v for v in C if v not in port(*s)]
    units=[]
    for p,I in bins(t):
        marks=[]
        X=[]
        keep=[]
        for d in I:
            U=turn(tails(t)[d],s)
            tag=bump(A,U)
            if not tag:
                tag=f'.save {len(X)}'
                keep.append(d)
                X.append(U)
            marks.append(tag)
        units.append((p,keep,X,marks))
    assert [i for _,I,_,_ in units for i in I]==list(usable_ids(C,s,tails(t)))
    return units


def in_strip(v):
    return -16<=v[0]<32 and -24<=v[1]


def left_mask(X):
    return all(in_strip(v) for x in X for v in x)


def right_mask(Y):
    return all(in_strip(v) for y in Y for v in closed(y))


def chunk(t,j,k,U):
    p,I,X,marks=U
    H=base(17,j)
    s=spec('SF',j)[1][k]
    name=segment(t,j,k,p)
    deps=sorted({key(t,d) for d in I})
    m,f=LABEL[t]
    out=start('TightMask','CliffRack',part(t,p),mesh(17,j),*deps)
    out += [f'namespace {name}',
            f'def site : Seat := {seat(s)}',
            f'def trace : List Mark := {arr(marks)}','',
            'def panes : List Panel := [',
            '  '+',\n  '.join(f'⟨turned site {item(t,d)},{d},{mask(x)},{mask(closed(x))}⟩'
                                for d,x in zip(I,X))+']','']
    out += [f'theorem credit : Cliff.Pack site {m} {f} panes := by']
    out += [f'  refine Cliff.Pack.add cliff{t}x{d} ?_' for d in I]
    out += ['  exact Cliff.Pack.nil _ _ _','',
            f'theorem checked : Cliff.Sheet {H} site {right(t)}.part{p} {m} {f} panes := by',
            '  apply Cliff.Sheet.make credit',
            '  · decide +kernel','  exact accepts_of trace (by decide +kernel)','',
            ]
    if left_mask(X):
        out+=['theorem ink : MarksOnly panes := by',
              '  unfold MarksOnly marksOnly inStrip',
              '  decide +kernel','']
    emit(name,out+[f'end {name}'])
    return name


def panels(t,j,k):
    H=base(17,j)
    s=spec('SF',j)[1][k]
    name=left(t,j,k)
    m,f=LABEL[t]
    Z=right(t)
    U=position(t,j,k)
    salt=modulus([x for _,_,X,_ in U for x in X])
    mods=[chunk(t,j,k,u) for u in U]
    out=start(Z,'PanelKeys',*mods)
    out += [f'namespace {name}',f'def site : Seat := {seat(s)}',
            'def panes := '+' ++ '.join(n+'.panes' for n in mods),'',
            f'theorem all_rows : Cliff.Sheet {H} site {Z}.stock {m} {f} panes :=',
            '  '+combine([n+'.checked' for n in mods],'Cliff.Sheet.pair'),'',
            f'theorem verified : Cliff.Rack {H} site {Z}.stock {m} {f} panes := by',
            '  apply all_rows.rack','  · exact checked_ids (by decide +kernel)',
            f'  exact Cliff.slots_free {salt} (by decide +kernel)','',f'end {name}']
    emit(name,out)


@cache
def place_w(j,k):
    C,S,_=spec("SF",j)
    s=S[k]
    W=stock('W')
    keep=list(usable_ids(C,s,W))
    A=[x for x in C if x not in port(*s)]
    R=[bump(A,turn(X,s)) for X in W]
    assert set(keep)=={i for i,m in enumerate(R) if not m}
    tags=arr(m or f'.save {keep.index(i)}' for i,m in enumerate(R))
    return keep,[turn(W[i],s) for i in keep],tags


@cache
def w_ids():
    return sorted({i for j in range(5) for k in locations(j,1) for i in place_w(j,k)[0]})


def w_key(i):
    return f'CliffTwo{w_ids().index(i)//5}'


def twins():
    assert set(w_ids())==set(wanted('W'))
    U={}
    for i in w_ids():
        g,h=U.setdefault(w_key(i),(set(),[]))
        n,p=receipt('W',i)
        g.add(n)
        h += [f'theorem doubleMark{i} : Cliff.Twin addWrow{i} :=',
              f'  Cliff.doubled {stamp(stock("W")[i],24)} {p} (by decide +kernel)','']
    for n,(g,h) in U.items():
        emit(n,start('CliffTag',*sorted(g))+h)


def w_panels(j,k):
    H=base(17,j)
    s=seat(spec('SF',j)[1][k])
    name=other(j,k)
    I,X,marks=place_w(j,k)
    units=[]
    for p in range(0,len(I),22):
        ids=I[p:p+22]
        nm=name+'s'+str(p)
        units.append(nm)
        mods=sorted({w_key(i) for i in ids})
        out=start('TightMask','CliffRack',mesh(17,j),*mods)+[f'namespace {nm}',
              f'def site : Seat := {s}','def panes : List Panel := [',
              '  '+',\n  '.join(f'⟨turned site addWrow{d},{i},{mask(X[i])},{mask(closed(X[i]))}⟩'
                                  for i,d in enumerate(ids,p))+']','']
        out+=['theorem credit : Cliff.Both site panes := by']
        out+=[f'  refine Cliff.Both.add doubleMark{d} ?_' for d in ids]
        out+=['  exact Cliff.Both.nil _','',
              f'theorem checked : Cliff.Side {H} site panes :=',
              '  Cliff.Side.make credit (by decide +kernel)','']
        if right_mask(X):
            out+=['theorem ink : HalosOnly panes := by',
                   '  unfold HalosOnly haloOnly inStrip',
                   '  decide +kernel','']
        out+=[f'end {nm}']
        emit(nm,out)
    out=start(*units)+[f'namespace {name}',f'def site : Seat := {s}',
          'def panes := '+' ++ '.join(n+'.panes' for n in units),'',
          f'theorem grouped : Cliff.Side {H} site panes :=',
          '  '+combine([n+'.checked' for n in units],'Cliff.Side.append'),'',
          f'theorem good : Cliff.Whole {H} site panes := by',
          f'  refine Cliff.Side.all grouped ?_ ?_ {marks} ?_',
          '  all_goals decide +kernel','']
    if right_mask(X):
        out+=['theorem ink : HalosOnly panes :=',
              '  '+combine([n+'.ink' for n in units],'HalosOnly.add'),'']
    emit(name,out+[f'end {name}'])


def main():
    twins()
    for j in range(5):
        for k in locations(j,1):
            w_panels(j,k)
    for t in TYPES:
        tips(t)
        for j in range(5):
            for k in locations(j,0):
                panels(t,j,k)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
