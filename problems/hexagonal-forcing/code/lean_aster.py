"""Kernel certificates for the exceptional four-way vertex of order ten.

The short arm occupies the distinguished post. The certificates below cover
all choices, certify the compatibility tests and separate the final lists.
"""
from itertools import combinations
from lean_centre12 import OUTPUT, check
from lean_star12 import (top, sides, mask, token, closed, POSTS, B, geometry,
                         front, tails, points, bump, arr, mixed)
from lean_wide_frames import bins32
from lean_join import at_post


def save(name, lines):
    src = '\n'.join(lines + ['', 'end Hex.Honey.Grow', ''])
    assert name not in OUTPUT
    OUTPUT[name] = src.replace('code/lean_five.py', 'code/lean_aster.py')


def sleeve(ids):
    out = top('SpokeTable', *sorted({f'Tips2G{i//6}' for i in ids}))
    for i in ids:
        nm = f'Arm2x{i}'
        X = tails(2)[0][i]
        geom,(P,L,_,_),sx,sy = geometry(nm, list(front)+X)
        a, = [a for a in P.terminals if {(x+sx,y+sy) for x,y in front} <= P.inter[a]]
        T = sorted((x-sx,y-sy) for x,y in P.inter[a])
        assert len(T) == 4 and a not in P.sources
        out += ['namespace '+nm, '',
                geom[geom.index('private theorem data_ok'):].rstrip(),
                '', 'def incoming4 : List Pt := '+points(T), '',
                f'theorem sleeve : WitnessSocket basePair.toFinset add2row{i}.toFinset true := by',
                '  refine data_ok.sleeve (X:=incoming4) ?_ ?_ ?_',
                '  · decide +kernel','  · decide +kernel',
                '  apply data_ok.socket_end (i:='+str(L.index(a))+')',
                '  · decide +kernel','  · decide +kernel',
                '  · unfold QuotientData.Hits','    decide +kernel',
                '  · unfold simple','    decide +kernel','','end '+nm,'']
    save('AsterSleeve',out)


def boards(ids, rows):
    out = top('AsterSmall','AsterSleeve','Post2A') + ['namespace Short21','']
    for j, (i, X) in enumerate(zip(ids, rows)):
        out += [f'def f{j} : Panel := ⟨turned postA add2row{i},{j},{mask(X)},{mask(closed(X))}⟩']
    out += ['', 'def pieces : List Panel := '+arr('f'+str(j) for j in range(len(ids))), '',
            'theorem listed : pieces.map Panel.cells=side2A := by decide +kernel','',
            'private theorem regular : ∀ x ∈ pieces, x.facts hubCells postA 5 := by',
            '  unfold Panel.facts Panel.ok','  decide +kernel','',
            'private theorem attached : Aster.Board pieces := by',
            '  unfold pieces']
    out += [f'  refine Aster.Board.add Arm2x{i}.ready Arm2x{i}.sleeve ?_' for i in ids]
    out += ['  simp [Aster.Board]', '',
            'theorem valid : ∀ x ∈ pieces, Aster.Small x :=',
            '  fun x h => ⟨regular x h,attached x h⟩', '', 'end Short21']
    save('AsterPanels',out)


def grid(rows):
    out = top('StarGrid', 'AsterPanels', 'AsterAccept') + ['namespace Short21', '',
           'def desk : Desk12 := ⟨pieces,pieces12B,pieces12C,pieces12D⟩','',
           'theorem stock : Aster.Lists desk := ⟨listed,listed12B,listed12C,listed12D⟩',
           'theorem legal : Aster.Ready desk := ⟨valid,positive12B,positive12C,positive12D⟩','']
    for j in range(1,4):
        t = POSTS[j]
        table = [arr(token(x,y) for y in rows[j]) for x in rows[0]]
        out += [f'private def proofA{t} : List (List (ℕ × ℕ)) := [',
                '  '+',\n  '.join(table)+']','',
                f'private theorem matrixA{t} : Desk12.ExactPair pieces pieces12{t} :=',
                f'  Desk12.certified_exact (K:=proofA{t}) (by decide +kernel)','']
    out += ['theorem all_pairs : desk.Exhaustive := ⟨matrixAB,matrixAC,matrixAD,',
            '  Star12.all_pairs.bc,Star12.all_pairs.bd,Star12.all_pairs.cd⟩', '', 'end Short21']
    save('AsterTable',out)


def catalog(rows):
    pools = {(i,j): {(a,b) for a,x in enumerate(rows[i]) for b,y in enumerate(rows[j])
                       if not bump(x,y)} for i,j in combinations(range(4),2)}
    accepted = [(a,b,c,d) for a,d in sorted(pools[0,3]) for b,c in sorted(pools[1,2])
                if all(((a,b,c,d)[i],(a,b,c,d)[j]) in pairs
                       for (i,j),pairs in pools.items())]
    shapes = [B+sum((rows[k][v] for k,v in enumerate(row)),[]) for row in accepted]
    assert all(len(set(S)) == len(S) == 84 for S in shapes)
    ids = [mixed(S) for S in shapes]
    assert len(set(ids)) == len(ids) == 532
    mods = []
    for i in range(len(rows[0])):
        mod = f'AsterSlice{i}'
        mods.append(mod)
        vs = [v for v, a in zip(ids, accepted) if a[0] == i]
        out = top('AsterSlices') + [f'namespace Short21.Block{i}', '',
                f'def sample := sectionAt [f{i}]','']
        chunks = []
        for j in range(0,len(vs),12):
            u = vs[j:j+12]
            nm = f'piece{j}'
            chunks.append(nm)
            out += [f'def {nm} : List ℤ := '+arr(map(str,u)), '',
                    f'private theorem {nm}_eq : ((sample.drop {j}).take {len(u)}).map shortKey={nm} := by',
                    '  decide +kernel','']
        out += ['def keys := '+' ++ '.join(chunks), '',
                f'theorem test : Labels [f{i}] keys := by',
                '  change sample.map shortKey=keys','  unfold keys',
                '  exact TagChunks.done ('+'TagChunks.next ('*(len(chunks)-1)+
                'TagChunks.first piece0_eq'+''.join(') '+s+'_eq' for s in chunks[1:])+') (by decide +kernel)',
                '',f'end Short21.Block{i}']
        save(mod,out)
    out = top(*mods) + ['namespace Short21','',
           'def keys := '+' ++ '.join(f'Block{i}.keys' for i in range(len(mods))), '',
           'theorem exact_keys : (Aster.population desk).map shortKey=keys :=',
           '  '+'Labels.add ('*(len(mods)-1)+'Block0.test'+
           ''.join(f') Block{i}.test' for i in range(1,len(mods))), '']
    out += bins32('boxes',ids,'keys')
    out += ['theorem distinct : keys.Nodup := by', '  apply Buck.check boxes_ok',
            '  simp only [boxes,Buck.distinct]', "  repeat\' apply And.intro", '  all_goals decide +kernel', '',
            'end Short21']
    save('AsterKeys',out)


def main():
    X, marks = at_post(2,'A')
    ids = [i for i,m in enumerate(marks) if m.startswith('.save')]
    assert len(ids) == len(X) == 6
    rows = [X]+[s[0] for s in sides()[1:]]
    sleeve(ids)
    boards(ids,X)
    grid(rows)
    catalog(rows)


if __name__ == '__main__':
    check(main)
