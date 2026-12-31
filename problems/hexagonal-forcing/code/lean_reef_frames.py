"""Two lists of 27-cell centres. In row 12 use the seven-port charts.
In row 24 add the 5-cell wing and independently certify the resulting
patch. The larger wings are still distinguished by their lengths.
"""
from reef_counts import (ordered, suffix, entries, diagram, board, socket, at, limits,
                         transforms, port, turn, all_tails)
from lean_nine_centers import (obstructions, supports, mesh_body, intro, row,
                               tag_list, port_list, seat, arr, pose, nodes, opt_order)
from lean_capes import start, save, check, points, closed, dominoes
from lean_trio import base, stem, site3


def emit(n,out):
    save('lean_reef_frames',n,out)


def hub(t,z):
    return f'ReefBase{t}c{z}'


def ordered_hub(j):
    return f'ReefTriple{j}'


def fee(t,z,u,v):
    return f'ReefFee{t}c{z}p{u}x{v}'


def active(t,z):
    C,S,P=diagram(t,z)
    return [(u,v) for u,v in P if at(t,z,u,'6')[0] and at(t,z,v,'W')[0]]


def marked(j):
    C,S,G,R=ordered(j)
    B=stem(17,j)
    H=base(17,j)
    name=ordered_hub(j)
    out=start('ReefRoute',B)
    out += [f'namespace {name}',f'open {B} (posts pick tags group)',
            f'open {mesh6(j)} (mesh order geometry shell)','',
            'def positions : List Trio.Seats := '+arr(site3(S,s) for s in R),'']
    from lean_trio import triples
    from nine_frames import tables
    P=tables(C)[2][0]
    for r,(s,i,d) in enumerate(triples(17,j)[1]):
        k=str(d in P.sources).lower()
        out += [f'private theorem test{r} : ∀ y ∈ posts, ∀ z ∈ posts,',
                f'    Price3 2 false tags ({i},{k}) y z →',
                f'      Reef.Allowed {H} positions group {seat(s)} (pick y.1) (pick z.1) := by',
                '  decide +kernel','']
    out += [f'theorem reductions : Reef.Pass {H} tags posts pick positions group := by',
            '  intro x h','  simp only [posts,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in S)]
    out += [f'  · exact test{r}' for r in range(len(S))]
    out += ['',f'theorem cover {{Z : Stock}} (f : ∀ p ∈ positions, Reef.Balcony Z {H} p) :',
            f'    Reef.Route Z {H} :=',
            f'  Reef.routed (geometry.identify (by decide) shell) {B}.bounds {B}.found reductions f',
            '',f'end {name}']
    emit(name,out)


def mesh6(j):
    return f'NineBaseSF{j}'


def spot24(z):
    from lean_shores import windows, transform, PAIRS
    j,a,i=entries(24)[z]
    C,S=ordered(j)[:2]
    p=S[a][0]
    U=port(*S[a])|set(turn(all_tails(2)[i],S[a]))
    assert len(U)==7
    for _,X,B in windows(U|{p}):
        if p not in B:
            continue
        k,g=transform(X,B)
        R,L=PAIRS[k]
        seq=[min(U)]
        rest=U-set(seq)
        for q in seq:
            add=sorted(closed([q])&rest)
            seq+=add
            rest-=set(add)
        assert not rest
        return (f'(E:={points(seq[::-1])}) (p:={str(p).replace(" ","")}) '
                f'(w:=({points(R)},{points(L)})) (g:={pose(g)})')
    raise AssertionError(z)


def center(t,z):
    C,S,P=diagram(t,z)
    j,a,i=entries(t)[z]
    G=list(transforms(C,set(C)))
    name=hub(t,z)
    V=active(t,z)
    X,shift,(sizes,fields,view)=board(t,z)
    m=sizes[2]
    if t==12:
        ports,tags=obstructions(C,S,3,1)
        H=f'cells7x{j}'
        out=start('NinthFloors','ReedVenue','BudMask',f'ColdChart7x{j}','Grid7')
        out += [f'namespace {name}',f'open CChart7x{j} (mesh order nextStep)','',
                f'def shape := {H}','']+intro(H)
        var='x' if ports else '_x'
        out += [tag_list(tags),port_list(m,ports),
                f'def place ({var} : Fin {m}) : Seat := '+
                ''.join(f'if x.val={k} then {seat(s)} else ' for (k,d),s in zip(ports,S))+'((0,0),0)',
                'def choices : List (Seat × Seat) := '+arr('('+seat(S[u])+','+seat(S[v])+')' for u,v in P),
                'def motions : List Pose := '+arr(map(pose,G)),'',
                f'theorem pruning : Pruned order (depth 3 1) tags posts := by',
                '  refine ⟨geometry.law,?_,?_⟩','  · decide +kernel','  · unfold sweep','    decide +kernel','',
                f'theorem placed : ∀ x ∈ posts, SeatsAt {H} mesh.block [x] [place x.1] := by',
                '  unfold SeatsAt','  decide +kernel','',
                f'theorem checked : PairDesk {H} false 3 1 tags posts place choices motions := by',
                *supports(S,P,C,'false'),'',
                'theorem cover {Z : Stock}',
                '    (z : ∀ p ∈ choices, JoinsAt Z shape p.1 p.2 add6 addW) :',
                f'    Books.Reed.Venue add6 addW Z 3 1 {H} :=',
                '  Books.Reed.venue_works (by simp) (geometry.identify (by decide) shell)',
                '    pruning placed checked z','']
        if V:
            U=dominoes(C)
            assert len(U)==7
            out+=['def sites : List Seat := '+arr(map(seat,U)),
                  'theorem buds : Buds shape shape.toFinset 7 sites := by decide +kernel','']
    else:
        H='listed'
        out=start('NinthFloors','ReefThird',stem(17,j),'BudMask')
        if V:
            out += [mesh_body(name,sizes,fields,shift).replace('digit ', 'Hex.Table.digit '),
                    'def listed : List Pt := '+points([(p-shift[0],q-shift[1]) for p,q in X]),'']+intro(H)
        else:
            out += [f'namespace {name}']
        out+=[f'def shape := {base(17,j)} ++ turned {seat(S[a])} add2row{i}',
              'def motions : List Pose := '+arr(map(pose,G)),'']
        if V:
            out+=['theorem same : shape.toFinset=listed.toFinset := same_iff.mp (by decide +kernel)','']
    out+=['theorem turns : AllTurns shape motions := by',
          '  apply all_turns (by decide +kernel)','  unfold Survey','  decide +kernel','']
    for u in sorted({k for p in V for k in p}):
        i=socket(t,z,u)
        s=S[u]
        if t==12:
            assert i==ports[u][0]
        out += [f'theorem ready{u} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by',
                f'  apply mesh.socket_at (s:={seat(s)}) geometry.layout',
                '  · decide +kernel','  · decide +kernel','  unfold QuotientData.Hits',
                '  decide +kernel','']
    emit(name,out+[f'end {name}'])
    for u,v in V:
        limits(t,z,u,v)
        i=socket(t,z,u)
        r=socket(t,z,v)
        s,w=seat(S[u]),seat(S[v])
        full=(1<<m)-1
        mask=full^(1<<i | 1<<r)
        sub=fee(t,z,u,v)
        out=start('ReefSign',name)+[f'namespace {sub}',f'open {name}','']
        for title,b,d in [('lo',full,2),('hi',full^(1<<r),3)]:
            bins,rs=nodes(*view,start=(b,mask),choose_order=opt_order)
            assert not any(bins[:d]),(t,z,u,v,title,bins)
            out += [f'def {title} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        out += [f'theorem paid : HalfCredit shape.toFinset (Seat.cap {s}).toFinset',
                f'    (Seat.cap {w}).toFinset (tint ({s} : Seat).2) (tint ({w} : Seat).2) 3 := by']
        if t==24:
            out += [f'  rw [{name}.same]']
        out += [f'  refine geometry.half (s:={s}) (t:={w}) ready{u} ready{v} ?_ ?_ ?_ lo hi ?_ ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','',
                f'theorem badge : Reef.Signal {t} shape {s} {w} := by']
        if t==12:
            out += ['  exact .inl ⟨rfl,buds.two (by decide +kernel) (by decide +kernel)⟩']
        else:
            out += [f'  exact .inr ⟨rfl,Reef.island {spot24(z)} (by decide +kernel)⟩']
        emit(sub,out+['',f'end {sub}'])


def main():
    for j in range(5):
        marked(j)
    for t in (12,24):
        for z in range(len(entries(t))):
            center(t,z)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
