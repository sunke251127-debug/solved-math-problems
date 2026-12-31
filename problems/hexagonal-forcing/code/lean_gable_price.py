"""Exact marks and pin costs for the five order-ten cases with one trivalent end."""
from gable_counts import TYPES, O, COMMON, COUNTS, classify, arms, rhs, shell, usable
from lean_pivots import geometry, arm_name, front, shelling, walk, nodes, opt_order, row
from lean_capes import start, save, check, seat, points, arr, dominoes
from lean_cliff_panels import stamp
from functools import cache


def emit(n,out):
    save('lean_gable_price',n,out)


def lengths(t):
    return {5:(1,5,42),14:(2,4,33),22:(3,3,25)}[COMMON[t]]


def marks(t):
    if t==13:
        return ((2,7),(2,6))
    return ((24,1),(33 if t==20 else 24,1))


def menu(t):
    return f'GableArms{t}' if t!=32 else 'TailsW'


def name(t):
    return f'gableRight{t}' if t!=32 else 'branchW'


def item(t,i):
    return name(t)+f'row{i}'


def units(t):
    assert t!=32
    out=start('NonaBoard')
    out.remove('open Charge Saddle Saddle.Gauge Shores')
    X=rhs(t)
    assert len({frozenset(u) for u in X})==len(X)
    assert all(len(u)==lengths(t)[2] for u in X)
    out += [f'def {item(t,i)} : List Pt := {points(U)}' for i,U in enumerate(X)]
    out += ['',f'def {name(t)} : Stock := '+arr(item(t,i) for i in range(len(X)))]
    emit(menu(t),out)


def lump(t,i):
    return f'GableCost{t}x{i}'


def mark(t,i):
    return f'GableTag{t}g{i//12}'


def position(t,i):
    return f'GableRoot{t}x{i}'


def entry(t,z,side):
    j,r,q=classify(t)[0][z][0]
    D,K,U=shell(t,j,r)
    site=q^side
    return D,K[site],usable(t,j,r,site,side)


def floor_lines(name,m,view,cost,start_pair):
    F,R=nodes(*view,start=start_pair,choose_order=opt_order)
    assert not any(F[:cost]),(name,F[:cost+1])
    return [f'def {name} : List (Row {m}) := [\n  '+',\n  '.join(map(row,R))+']','']


def credit(t,i):
    U=rhs(t)[i]
    B=lump(t,i)
    body,view,sx,sy=geometry(B,set(U)|front)
    P,order,up,_=view
    p,=[w for w in P.terminals if P.inter[w]=={(x+sx,y+sy) for x,y in front}]
    w=order.index(p)
    assert not up[w] and len(P.blocks[p])==10
    m=P.n
    full=(1<<m)-1
    k=lengths(t)[1]
    out=start('GableAnchor',menu(t))+[body]
    out[out.index('open Charge Saddle Saddle.Gauge Shores')]='open Charge'
    out+=floor_lines('pinTable',m,view,k,(full,full^(1<<w)))
    out += [f'theorem limb : LockedArm basePair.toFinset {item(t,i)}.toFinset true {k} := by',
            f'  refine data_ok.arm (i:={w}) ?_ ?_ ?_ pinTable ?_ ?_ ?_',
            '  · decide +kernel','  · unfold QuotientData.Hits;decide +kernel',
            '  · unfold simple;decide +kernel','  all_goals decide +kernel','',f'end {B}']
    emit(B,out)


def leaf_proof(E,lock,U,k,b):
    m,f=b
    if m==2:
        B=[s for s in dominoes(front|set(U)) if s!=((0,0),0)]
        assert len(B)==f,(E,B)
        rule=f'private_ends (C:={arr(map(seat,B))})'
    else:
        # Cliff.Spot names its extracted subcomponent E. Here D is that component.
        rule='internal '+stamp(U,m).replace('(E:=','(D:=')
    return [f'    Gauge.Gable.Proof {E} {k} {m} {f} := by',
            f'  apply Gauge.Gable.{rule} {lock}','  decide +kernel','']


def pinned(t,i,b):
    return f'gable{t}x{i}by{b[0]}'


def tag(t,ids):
    groups={}
    for i in sorted(ids):
        deps,lines=groups.setdefault(mark(t,i),(set(),[]))
        if t==32:
            dep=arm_name(i)
            k=4
            ledger=[(2,7),(24,1)]
        else:
            dep=lump(t,i)
            k=lengths(t)[1]
            ledger=[marks(t)[1]]
        deps.add(dep)
        for b in ledger:
            lines += [f'theorem {pinned(t,i,b)} :']
            lines += leaf_proof(item(t,i),dep+'.limb',rhs(t)[i],k,b)
    for m,(deps,lines) in groups.items():
        emit(m,start('GableRack',*sorted(deps))+lines)


def layout(t,z):
    return f'GableBase{t}c{z}'


def core(t,z):
    j,r,q=classify(t)[0][z][0]
    D,K,U=shell(t,j,r)
    s,w=map(seat,(K[q],K[1-q]))
    nm=layout(t,z)
    body,view,sx,sy=geometry(nm,set(D))
    P,order,up,_=view
    p,={P.block[v] for x,y in U for v in walk((x+sx,y+sy))}
    i=order.index(p)
    assert not up[i] and p in P.terminals and P.inter[p]=={(x+sx,y+sy) for x,y in U}
    assert K[q][1]%2==K[1-q][1]%2==0
    m=P.n
    full=(1<<m)-1
    k,l,n=lengths(t)
    a,b=marks(t)
    out=start('GableList')+[body]
    out += [f'def room : List Pt := {points(U)}',
            f'def shape : List Pt := {points(D)}',f'def west : Seat := {s}',
            f'def east : Seat := {w}','']
    out+=floor_lines('lo',m,view,k,(full,full))
    freed=full^(1<<i)
    out+=floor_lines('hi',m,view,k,(freed,freed))
    out += [f'theorem paid : SupportedPivot shape.toFinset room.toFinset true {k} := by',
            '  rw [show shape.toFinset=cells.toFinset from same_iff.mp (by decide +kernel)]',
            f'  refine data_ok.center_pivot (i:={i}) ?_ ?_ ?_ lo hi ?_ ?_',
            '  · decide +kernel','  · unfold QuotientData.Hits;decide +kernel',
            '  · unfold simple;decide +kernel','  all_goals decide +kernel','',
            'theorem scheme : Gauge.Gable.SetUp shape room west east := by decide +kernel','',
            f'theorem rigid : Gauge.Gable.Lock 51 {84-n} shape west east := by',
            '  unfold Gauge.Gable.Lock','  decide +kernel','',
            f'theorem badge : Gauge.Gable.Row {t} {84-n} {a[0]} {a[1]} {b[0]} {b[1]}',
            '    shape.toFinset ((Seat.cap west).toFinset) ((Seat.cap east).toFinset) := by']
    if t==13:
        B=dominoes(D)
        assert len(B)==5,B
        out += ['  refine .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩',
                f'  exact (show Buds shape (shape.toFinset \\ ((Seat.cap west).toFinset ∪ (Seat.cap east).toFinset)) 5 {arr(map(seat,B))}',
                '    from by decide +kernel).all']
    else:
        rule={20:'.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)',
              27:'.inr (.inr (.inl ⟨.inl ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩))',
              29:'.inr (.inr (.inl ⟨.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩))',
              32:'.inr (.inr (.inr ⟨rfl,rfl⟩))'}[t]
        out+=['  exact '+rule]
    emit(nm,out+['',f'end {nm}'])


def main():
    shared=set()
    for t in TYPES:
        reps,_,X,Y=classify(t)
        assert sum(v[3] for v in reps)==COUNTS[t]
        shared.update(X)
        if t==32:
            shared.update(Y)
        else:
            units(t)
            for i in sorted(Y):
                credit(t,i)
            tag(t,Y)
        for i in range(len(reps)):
            core(t,i)
    tag(32,shared)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
