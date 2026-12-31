"""Verified packets of compatible pairs around a marked six-cell end."""
from lean_gable_price import (TYPES, lengths, marks, classify, usable, entry, layout,
                              rhs, menu, name, item, mark, pinned, start, save, check,
                              seat, arr)
from lean_cliff_panels import (left_mask, right_mask, combine, mask, closed, bump, port, turn,
                                modulus)
from lean_pier_matrix import table


def emit(n,out):
    save('lean_gable_panels',n,out)


def block(t,z,l):
    return f'GablePanel{t}c{z}s{l}'


def group(t,z):
    return f'GablePair{t}c{z}'


def ink(l):
    return ('HalosOnly','haloOnly') if l else ('MarksOnly','marksOnly')


def panel(t,z,l):
    B=layout(t,z)
    nm=block(t,z,l)
    D,s,(I,X)=entry(t,z,l)
    j=32 if not l else t
    a,b=marks(t)[l]
    k,n=lengths(j)[1:]
    A=[p for p in D if p not in port(*s)]
    data=[bump(A,turn(C,s)) for C in rhs(j)]
    assert set(I)=={u for u,c in enumerate(data) if not c} and I
    trace=arr(c or f'.save {I.index(u)}' for u,c in enumerate(data))
    site=B+('.east' if l else '.west')
    H=B+'.shape'
    colour=right_mask(X) if l else left_mask(X)
    parts=[]
    for i in range(0,len(I),18):
        ids=I[i:i+18]
        seg=nm+'g'+str(i)
        parts.append(seg)
        deps=sorted({mark(j,d) for d in ids})
        out=start('TightMask','GableRack',B,menu(j),*deps)
        out += [f'namespace {seg}',f'def site := {site}','def panes : List Panel := [',
                '  '+',\n  '.join(f'⟨turned site {item(j,d)},{u},{mask(X[u])},{mask(closed(X[u]))}⟩'
                                  for u,d in enumerate(ids,i))+']','',
                f'theorem pins : Gauge.Gable.Pins site {k} {a} {b} panes := by']
        out += [f'  refine Gauge.Gable.Pins.add {pinned(j,d,(a,b))} ?_' for d in ids]
        out += ['  exact Gauge.Gable.Pins.nil _ _ _ _','',
                f'theorem good : Gauge.Gable.PageSide {H} site {k} {n} {a} {b} panes :=',
                '  Gauge.Gable.PageSide.make pins (by decide +kernel) (by decide +kernel)','']
        if colour:
            p,q=ink(l)
            out += [f'theorem ink : {p} panes := by',
                    f'  unfold {p} {q} inStrip','  decide +kernel','']
        emit(seg,out+[f'end {seg}'])
    out=start(*parts)+[f'namespace {nm}',f'def site := {site}',
          'def panes := '+' ++ '.join(h+'.panes' for h in parts),'',
          f'theorem page : Gauge.Gable.PageSide {H} site {k} {n} {a} {b} panes :=',
          '  '+combine([h+'.good' for h in parts],'Gauge.Gable.PageSide.join'),'',
          f'theorem tested : Gauge.Gable.Rack {H} site {name(j)} {k} {n} {a} {b} panes := by',
          f'  refine Gauge.Gable.PageSide.attach page ?_ ?_ {trace} ?_',
          '  · decide +kernel',f'  · exact Cliff.slots_free {modulus(X)} (by decide +kernel)',
          '  decide +kernel','']
    if colour:
        p=ink(l)[0]
        out += [f'theorem ink : {p} panes :=',
                '  '+combine([h+'.ink' for h in parts],p+'.add'),'']
    emit(nm,out+[f'end {nm}'])


def matrix(t,z,L,R):
    X=entry(t,z,0)[2][1]
    Y=entry(t,z,1)[2][1]
    if left_mask(X) and right_mask(Y):
        halo=[int(mask(closed(y)),16) for y in Y]
        n=sum(not (a&b) for a in [int(mask(x),16) for x in X] for b in halo)
        return n,[f'theorem matrix : Charted false {L}.panes {R}.panes {n} 0 :=',
                  f'  ⟨tight_all {L}.ink {R}.ink,by decide +kernel,by decide +kernel⟩','']
    return table(L+'.panes',R,X,Y)


def packet(t,z):
    B=layout(t,z)
    nm=group(t,z)
    L,R=block(t,z,0),block(t,z,1)
    k,n=lengths(t)[1:]
    total,lines=matrix(t,z,L,R)
    assert total==classify(t)[0][z][3]
    out=start('GableList',L,R)+[f'namespace {nm}',f'open {B}','']+lines
    out += ['def entry : Gauge.Gable.Packet :=',
            f'  (shape,⟨(west,east),layouts false shape {L}.panes {R}.panes,tally {total} 0 Saddle.identity⟩)','',
            f'theorem checked : Gauge.Gable.Certified (OfTree {t}) 51 {84-n} branchW {name(t)} entry :=',
            f'  Gauge.Gable.bundle paid scheme {L}.tested {R}.tested (by decide +kernel)',
            '    (by decide) (by decide) badge matrix rigid','',f'end {nm}']
    emit(nm,out)


def atlas(t):
    U=classify(t)[0]
    V=[group(t,i) for i in range(len(U))]
    nm=f'GableAtlas{t}'
    n=lengths(t)[2]
    out=start(*V)+[f'namespace {nm}','',
        'def slots : List Gauge.Gable.Packet := '+arr(x+'.entry' for x in V),
        'def stock := Gauge.Gable.contents slots','',
        f'theorem exact_entries : ∀ p ∈ slots, Gauge.Gable.Certified (OfTree {t}) 51 {84-n} branchW {name(t)} p := by',
        '  intro p h','  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at h',
        '  rcases h with '+'|'.join('rfl' for _ in V)]
    out += ['  · exact '+x+'.checked' for x in V]
    out += ['',f'theorem exact_pairs : slots.Pairwise (Gauge.Gable.Distinguish 51 {84-n}) := by',
            '  unfold Gauge.Gable.Distinguish Gauge.Gable.Stamp','  decide +kernel','']
    for i,v in enumerate(V):
        B=layout(t,i)
        out += [f'theorem at{i} : JoinsAt stock {B}.shape {B}.west {B}.east branchW {name(t)} :=',
                f'  Gauge.Gable.happens (V:=slots) (p:={v}.entry) {v}.checked',
                f'    (List.mem_of_getElem? (i:={i}) rfl)','']
    out += [f'theorem counts (u : ∀ A, OfTree {t} A → Within stock A) :',
            f'    Result (OfTree {t}) stock (total (slots.map fun p => p.2.score)) :=',
            '  Gauge.Gable.listed exact_entries exact_pairs u','',f'end {nm}']
    emit(nm,out)


def main():
    for t in TYPES:
        for z in range(len(classify(t)[0])):
            panel(t,z,0)
            panel(t,z,1)
            packet(t,z)
        atlas(t)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
