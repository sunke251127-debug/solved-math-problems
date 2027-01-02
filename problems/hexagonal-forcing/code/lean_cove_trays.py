"""Rigid extensions and the long arm table for tree 1.
Split the catalogue on the input side. All ten link geometries are checked
on each batch, including those with no placements on the chosen hub.
"""
from functools import cache
from lean_cove_ends import bodies, slices, prices, points, tables, seat, arr
from lean_capes import start, save, check, bump, turn, port, closed, stock, setting
from lean_join import rooms, extend_rooms, Posts, Hub, front
from lean_assembly import mesh_body, shelling
from lean_shores import data
from lean_long_frames import mask
from lean_pier_matrix import table
from lean_pier_trays import panel
from lean_cape_pages import combine


def emit(n,out):
    save('lean_cove_trays',n,out)


LABELS=(4,5,8)


def relay():
    out=start('CoveAdd')
    for j in LABELS:
        R,s=rooms()[j]
        T=shelling({(x+3,y+3) for x,y in R})
        sizes,fields,_=tables(T)
        assert sizes[2:4]==(1,0)
        # QuotientData.sideArc is total. Use the loop witnessed by side 0 of
        # cell 0 in the single component. Exact checks the witness itself.
        fields.update(fromE=0,toE=0,face=0,side=0)
        sizes=(*sizes[:3],1,sizes[4])
        body=mesh_body(f'CoveRelay{j}',sizes,fields,(3,3)).split('def bitsAt')[0]
        out += [body.replace('digit ','Hex.Table.digit '),
                'def cells : List Pt := '+points([(x-3,y-3) for x,y in T]), '',
                'theorem rock : RigidPatch cells.toFinset := by',
                '  apply mesh.rigid_single','  · decide',
                '  · unfold Layout.lists','    decide +kernel',
                '  · unfold Layout.Correct','    decide +kernel',
                '  · constructor','    · unfold Mesh.Verified','      decide +kernel',
                '    · unfold QuotientData.Paths','      decide +kernel',
                '    · unfold QuotientData.Project','      decide +kernel',
                '    · unfold QuotientData.Exact','      decide +kernel','',
                'def site : Seat := '+seat(s),'def room : List Pt := '+points(R),'',
                'theorem bridge : Extension site room := by',
                '  refine ⟨?_,?_,?_,?_,?_⟩',
                '  · rw [show room.toFinset=cells.toFinset by decide +kernel]','    exact rock',
                '  all_goals decide +kernel','',
                f'end CoveRelay{j}','']
    emit('CoveRelay',out)


@cache
def batch(a):
    indices=slices()[a]
    U,C=extend_rooms([bodies()[j] for j in indices])
    pairs={}
    for j,line in enumerate(C):
        for i,t in zip(indices,line[1:-1].split(',')):
            if t.startswith('.save'):
                pairs[int(t.split()[1])]=(j,i)
    assert len(U)==len(pairs)
    # A rejection carries a cell index in hubCells, whose shelling order
    # differs from the sorted coordinates used for the initial fit test.
    H=setting(2,0)[0]
    assert set(H)==set(Hub)
    R=[p for p in H if p not in port(*Posts['A'])]
    X=[]
    trace=[]
    hits=[]
    for z,x in enumerate(U):
        V=turn(x,Posts['A'])
        hit=bump(R,V)
        if not hit:
            hit=f'.save {len(X)}'
            X.append(V)
            hits.append(z)
            assert pairs[z][0] in LABELS
        trace.append(hit)
    return U,C,pairs,X,trace,hits


@cache
def shifts():
    L=[0]
    for j in range(len(slices())):
        L.append(L[-1]+len(batch(j)[3]))
    assert L[-1]==1498
    return L


def frame(a):
    U,C,pairs,X,trace,hits=batch(a)
    name=f'CoveLinks{a}'
    out=start('CoveRelay',f'CoveBase{a//14}')
    out += ['namespace '+name]
    for z in range(len(U)):
        j,i=pairs[z]
        if j in LABELS:
            body=f'turned CoveRelay{j}.site branchP12row{i} ++ without CoveRelay{j}.room basePair'
        else:
            R,s=rooms()[j]
            body=f'turned {seat(s)} branchP12row{i} ++ without {points(R)} basePair'
        out += [f'def arm{z} : List Pt := {body}']
    out += ['def links : Stock := '+arr(f'arm{z}' for z in range(len(U))),
            'def marks : List (List Mark) := [','  '+',\n  '.join(C)+']','',
            f'theorem covered : TailList branchP12part{a} links := by',
            '  apply tails_of_review (K:=marks)','  decide +kernel','',
            'end '+name]
    emit(name,out)


def drawer(a):
    U,C,pairs,X,trace,hits=batch(a)
    name=f'CoveDeck{a}'
    edges=f'CoveLinks{a}'
    deps={'CapeBase2x0',edges}
    for z in hits:
        deps.add(prices()[pairs[z][1]][0])
    base=shifts()[a]
    parts=[]
    for r in range(0,len(hits),10):
        tag=f'CoveBid{a}x{r//10}'
        parts.append(tag)
        out=start(*sorted(deps-{'CapeBase2x0'}))+[f'open {edges}',f'namespace {name}','']
        for z in hits[r:r+10]:
            j,i=pairs[z]
            form,g=data(U[z])
            out+=[f'theorem bid{z} : BiEnd arm{z} :=',
                  f'  {prices()[i][1]}.join CoveRelay{j}.bridge (by decide +kernel)',
                  f'    {g} {form} (by decide +kernel) (by decide +kernel)','']
        emit(tag,out+['end '+name])
    out=start('CapeBase2x0',*parts)+[f'open {edges}',f'namespace {name}','']
    rows=[]
    for t,z in enumerate(hits):
        x=X[t]
        rows.append(f'⟨turned postA arm{z},{base+t},{mask(x)},{mask(closed(x))}⟩')
    out += ['def panes : List Panel := [','  '+',\n  '.join(rows)+']','']
    chain='BiList.nil postA'
    for t,z in reversed(list(enumerate(hits))):
        x=X[t]
        chain=(f'BiList.add (s:=postA) (i:={base+t}) (u:={mask(x)}) (v:={mask(closed(x))})\n'
               f'    bid{z} (\n    {chain})')
    out += ['theorem both : BiList postA panes :=','  '+chain,'',
            'def trace : List Mark := '+arr(trace),'',
            f'theorem wide : Wide hubCells postA branchP12part{a} {edges}.links panes := by',
            f'  exact ⟨{edges}.covered,accepts_of trace (by decide +kernel),',
            '    ⟨both.kit,by decide +kernel⟩,both.flags⟩','',
            'def scores : List ℤ := '+arr(str(sum((x+43*y)**3 for x,y in X[t])) for t in range(len(X))),
            'def ids : List ℕ := '+arr(str(base+t) for t in range(len(X))),
            'theorem score_eq : panes.map Saddle.line=scores := by decide +kernel',
            'theorem index_eq : panes.map Panel.ix=ids := by decide +kernel',
            '',f'end {name}']
    emit(name,out)


@cache
def short(t):
    from lean_capes import usable_ids
    seq=usable_ids(Hub,Posts['ABC'[t]],stock('6'))
    assert len(seq)==13
    return panel(2,0,t,'6',seq)[:2]


def collide(a):
    n=f'CoveMeet{a}'
    out=start('RowStats',f'CoveDeck{a}',*(short(t)[0] for t in (1,2)))
    counts=[]
    for t in (1,2):
        L=f'CoveDeck{a}'
        R,Y=short(t)
        count,body=table(L+'.panes',R,batch(a)[3],Y)
        out += ['namespace '+n+f'z{t}']+body+['end '+n+f'z{t}','']
        counts.append(count)
    emit(n,out)
    return counts


def main():
    relay()
    counts=[]
    for a in range(len(slices())):
        frame(a)
        drawer(a)
        counts.append(collide(a))
    print('admitted',shifts()[-1],'jointly legal',list(map(sum,zip(*counts))))


if __name__=='__main__':
    check(main)
