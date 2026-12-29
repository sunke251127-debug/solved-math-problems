"""Full quotient, forcing spectra and incidence witnesses for order 16.

Regenerate in the problem directory with python3 -B -S code/lean_sixteen.py.
Permutation data only changes the size of the decision proofs. For any
permutation, the two-way implication at every transition is checked by Lean.
"""
import json
from pathlib import Path
from lean57 import shelling
from lean_shapes import points
from lean_spectra import mesh_body, tables, nodes, row
from lean_centre12 import OUTPUT, check, save

BASE = Path(__file__).resolve().parents[1]
PIVOTS = [
    [22, 63, 17, 20, 28, 77, 47, 49, 14, 21, 15, 64, 79, 66, 51, 86, 72, 18, 12, 31, 6, 10, 56, 55, 69, 5, 83, 40, 73, 59, 32, 89, 38, 81, 53, 44, 2, 43, 0, 80, 67, 11, 9, 16, 4, 50, 29, 65, 37, 8, 3, 48, 78, 68, 30, 24, 52, 82, 87, 58, 74, 34, 19, 13, 70, 85, 41, 57, 7, 60, 35, 75, 91, 25, 61, 46, 42, 90, 1, 36, 45, 27, 39, 62, 76, 92, 88, 71, 84, 33, 26, 23, 54],
    [56, 21, 82, 38, 15, 30, 68, 20, 78, 65, 79, 54, 1, 36, 27, 43, 75, 44, 52, 73, 63, 6, 13, 25, 9, 50, 49, 72, 8, 62, 5, 64, 35, 51, 26, 17, 76, 53, 29, 18, 4, 37, 3, 74, 10, 0, 46, 45, 42, 28, 77, 19, 11, 58, 14, 83, 69, 7, 32, 66, 40, 81, 12, 57, 59, 70, 33, 22, 86, 60, 41, 2, 48, 85, 34, 47, 24, 61, 71, 39, 31, 87, 84, 67, 23, 80, 16, 55],
    [14, 49, 18, 35, 72, 25, 62, 19, 76, 2, 63, 74, 52, 39, 85, 57, 32, 44, 46, 81, 70, 59, 60, 69, 23, 33, 41, 10, 6, 13, 34, 82, 61, 11, 71, 1, 87, 40, 80, 58, 48, 47, 86, 29, 66, 12, 7, 5, 27, 53, 51, 64, 73, 8, 36, 26, 65, 75, 50, 17, 4, 42, 9, 77, 28, 21, 24, 0, 3, 38, 83, 79, 43, 45, 31, 55, 67, 37, 20, 15, 54, 78, 30, 22, 68, 84, 16, 56],
    [65, 79, 56, 13, 21, 38, 82, 66, 30, 22, 14, 57, 55, 37, 45, 81, 44, 78, 2, 31, 28, 74, 34, 62, 51, 50, 25, 7, 10, 5, 61, 49, 8, 60, 71, 6, 48, 40, 41, 24, 33, 1, 69, 15, 32, 46, 23, 16, 67, 58, 70, 11, 59, 47, 68, 53, 18, 73, 36, 27, 43, 4, 42, 76, 39, 0, 29, 9, 3, 20, 80, 17, 52, 35, 72, 63, 26, 77, 19, 12, 64, 54, 75],
    [42, 27, 36, 2, 78, 49, 43, 83, 68, 20, 35, 62, 47, 25, 75, 76, 61, 19, 46, 16, 74, 51, 28, 21, 52, 38, 14, 4, 67, 9, 31, 80, 70, 87, 10, 56, 29, 0, 59, 72, 34, 88, 24, 41, 11, 5, 60, 89, 15, 73, 12, 33, 71, 6, 58, 84, 65, 50, 53, 64, 37, 7, 79, 3, 26, 48, 13, 63, 8, 1, 77, 39, 54, 45, 32, 85, 44, 81, 69, 40, 23, 57, 86, 66, 30, 18, 22, 55, 82, 17],
    [14, 5, 86, 68, 9, 30, 10, 55, 38, 28, 81, 67, 51, 50, 79, 66, 40, 1, 32, 36, 2, 75, 25, 47, 77, 43, 42, 61, 46, 20, 35, 16, 74, 26, 21, 17, 62, 78, 48, 87, 56, 45, 44, 84, 71, 12, 6, 15, 59, 11, 33, 29, 80, 0, 64, 37, 52, 4, 53, 8, 82, 13, 27, 65, 49, 7, 3, 63, 76, 60, 73, 41, 89, 70, 34, 58, 24, 69, 54, 85, 39, 18, 72, 22, 31, 83, 23, 88, 19, 57],
    [56, 22, 84, 68, 38, 83, 67, 16, 31, 21, 1, 80, 55, 37, 42, 54, 41, 30, 71, 59, 7, 4, 10, 45, 6, 3, 25, 34, 76, 26, 61, 49, 46, 60, 73, 65, 82, 8, 0, 11, 79, 52, 29, 9, 77, 5, 51, 64, 62, 35, 27, 48, 58, 72, 18, 13, 44, 32, 23, 69, 57, 17, 70, 12, 43, 33, 2, 74, 47, 40, 39, 24, 75, 63, 50, 19, 14, 36, 28, 20, 78, 66, 53, 15, 81],
    [34, 52, 19, 63, 13, 18, 76, 72, 61, 28, 2, 50, 74, 32, 69, 37, 24, 46, 38, 67, 57, 44, 22, 56, 31, 43, 3, 6, 10, 7, 66, 4, 45, 23, 58, 16, 47, 70, 40, 33, 68, 25, 0, 39, 8, 73, 11, 60, 26, 49, 71, 9, 5, 48, 35, 59, 62, 27, 51, 17, 53, 75, 42, 29, 36, 1, 41, 77, 14, 79, 30, 64, 54, 80, 20, 21, 78, 15, 12, 65, 81, 55],
    [51, 13, 26, 60, 76, 69, 8, 73, 16, 57, 70, 19, 12, 7, 47, 46, 67, 42, 15, 28, 21, 10, 53, 64, 61, 14, 52, 9, 40, 41, 62, 63, 36, 37, 0, 31, 24, 5, 29, 34, 35, 20, 2, 22, 55, 66, 43, 44, 30, 54, 23, 65, 6, 45, 3, 56, 4, 48, 1, 39, 32, 38, 25, 68, 74, 18, 33, 75, 59, 50, 27, 71, 58, 72, 17, 11, 49],
    [52, 62, 28, 14, 41, 66, 20, 54, 9, 64, 15, 42, 2, 31, 37, 46, 25, 74, 70, 36, 59, 49, 17, 26, 33, 4, 3, 50, 7, 58, 27, 72, 60, 76, 51, 5, 32, 48, 75, 38, 0, 69, 39, 24, 55, 8, 21, 40, 13, 6, 16, 10, 43, 53, 63, 61, 1, 65, 29, 34, 35, 44, 71, 67, 23, 57, 47, 12, 19, 30, 73, 56, 22, 18, 11, 68, 45],
    [28, 6, 65, 14, 52, 43, 22, 15, 64, 54, 2, 44, 69, 27, 42, 21, 33, 66, 34, 62, 51, 49, 11, 4, 38, 57, 25, 18, 59, 48, 56, 10, 37, 1, 26, 32, 39, 31, 58, 60, 19, 50, 40, 20, 5, 3, 13, 12, 7, 41, 0, 61, 63, 29, 67, 70, 45, 24, 36, 35, 55, 30, 17, 47, 53, 9, 68, 16, 8, 71, 46, 23],
    [80, 28, 68, 40, 47, 39, 18, 96, 23, 69, 81, 97, 9, 19, 10, 67, 79, 65, 46, 1, 94, 54, 53, 38, 91, 15, 77, 64, 93, 21, 7, 14, 35, 86, 43, 60, 73, 31, 59, 74, 88, 24, 63, 37, 51, 92, 52, 27, 0, 13, 45, 48, 34, 87, 4, 3, 26, 17, 78, 66, 95, 36, 22, 44, 75, 62, 16, 8, 89, 76, 33, 61, 90, 25, 58, 49, 2, 32, 85, 50, 42, 30, 56, 41, 71, 83, 5, 11, 57, 84, 20, 12, 6, 72, 29, 55, 70, 82],
    [59, 89, 75, 24, 60, 33, 43, 88, 35, 15, 74, 20, 78, 8, 64, 16, 94, 41, 1, 32, 84, 45, 56, 47, 90, 70, 22, 51, 80, 66, 50, 67, 27, 38, 81, 28, 5, 11, 18, 54, 12, 23, 0, 73, 61, 40, 25, 85, 91, 21, 71, 31, 82, 55, 68, 4, 65, 10, 79, 29, 17, 49, 83, 9, 39, 69, 53, 3, 30, 2, 52, 42, 46, 92, 86, 57, 34, 48, 76, 26, 62, 37, 63, 44, 36, 77, 13, 6, 93, 19, 72, 87, 58, 14, 7],
    [53, 64, 29, 40, 12, 6, 21, 65, 55, 14, 8, 42, 43, 69, 31, 37, 36, 67, 51, 19, 33, 62, 78, 10, 75, 26, 17, 60, 9, 48, 58, 23, 1, 72, 3, 25, 46, 16, 47, 32, 24, 5, 57, 4, 45, 70, 15, 30, 56, 44, 71, 68, 54, 0, 22, 13, 7, 41, 66, 74, 59, 49, 73, 27, 34, 39, 2, 38, 18, 79, 63, 52, 20, 35, 77, 61, 50, 76, 11, 28],
    [75, 11, 8, 61, 4, 46, 27, 78, 7, 3, 62, 48, 36, 63, 80, 50, 28, 70, 86, 24, 58, 57, 33, 39, 9, 32, 71, 5, 13, 10, 6, 87, 69, 56, 67, 83, 17, 0, 66, 30, 52, 81, 64, 51, 16, 12, 18, 53, 47, 77, 40, 26, 41, 76, 2, 35, 20, 34, 59, 44, 72, 25, 74, 21, 60, 73, 45, 14, 1, 38, 55, 84, 31, 85, 42, 43, 68, 23, 37, 54, 29, 19, 22, 82, 65, 15, 49, 79],
]


def selected():
    data = json.loads((BASE/'data'/'sixteen.json').read_text(encoding='utf-8'))
    return data['shapes']+data['paired']


def header(*imports):
    return ['import '+n for n in imports]+['', '/-! Generated by code/lean_sixteen.py. -/',
            'set_option maxHeartbeats 56000000', 'set_option maxRecDepth 26000',
            'namespace Hex.Honey.Grow',
            'open Hex.Table Hex.Frontier',
            'attribute [local instance 2500] Hex.Table.bounded', '']


def emit(name, lines):
    save('lean_sixteen', name, lines)


def instance(j, v):
    return certify_spectrum('Sample16'+chr(65+j), v, 16, PIVOTS[j], 'lean_sixteen')


def certify_spectrum(name, v, k, pivot, script):
    def write(n, lines):
        save(script, n, [s.replace('code/lean_sixteen.py', 'code/'+script+'.py')
                         for s in lines])

    X = v['cells']
    t = 2-min(y for _,y in X)
    T = shelling({(x+2,y+t) for x,y in X})
    sizes,F,view = tables(T)
    h,n,m,d,_ = sizes
    assert sorted(pivot)==list(range(m))
    p,rs = nodes(*view,choose_order=lambda *args: pivot)
    assert p[k] and not any(p[:k])
    assert [n*2,m,sum(p),p[k]]==[v['stats'][u] for u in [0,2,6,7]]
    G = mesh_body(name,sizes,F)
    lines = header('PanelPorts','SpectrumCheck')
    lines += [G, f'def shape : List Pt := {points(T)}','',
    '''theorem fits : mesh.Fit := by
  constructor
  · decide
  · unfold Layout.Correct
    decide +kernel
  · constructor
    · unfold Mesh.Verified
      decide +kernel
    · unfold QuotientData.Paths
      decide +kernel
    · unfold QuotientData.Project
      decide +kernel
    · unfold QuotientData.Exact
      decide +kernel

theorem listing : mesh.lists shape := by
  unfold Layout.lists
  decide +kernel''', '', 'end '+name]
    write(name+'Grid',lines)
    lines = header(name+'Grid')
    lines += ['namespace '+name,'','''theorem law : order.legal := by
  unfold Matrix.legal
  decide +kernel

theorem trace : mesh.links.accounts order nextStep := by
  unfold Links.accounts
  decide +kernel''','', 'end '+name]
    write(name+'Law',lines)
    lines = header(name+'Law','Exact')
    lines += ['namespace '+name,'', f'def steps : List (Row {m}) := [',
              '  '+',\n  '.join(map(row,rs))+']', '',
              f'def bins : Poly := {p}','',
              f'''theorem distribution : Report shape {h} bins := by
  apply validate mesh order nextStep steps fits.positive listing fits.shell fits.good law trace
  · decide +kernel
  · decide +kernel

theorem optimal : Optimal shape.toFinset {k} :=
  distribution.best (by rw [formula];decide) (by decide)''','', 'end '+name]
    write(name+'DAG',lines)
    return view,T


def chambers(view):
    from lattice import walk, near
    P, order, _, _ = view
    k = {j:i for i,j in enumerate(order)}
    parts = P.other
    links = [set().union(*(P.faces[p] for p in C)) for C in parts]
    g = [{j for j,U in enumerate(links) if i!=j and U&V} for i,V in enumerate(links)]
    q = list(map(len,links))
    r, = [i for i,t in enumerate(q) if t==8 or (t==4 and len(g[i])==4)
          or (t==6 and sum(q[j]==6 for j in g[i])>=2)]
    perm = [r]+sorted(g[r],key=lambda i:(q[i]!=6,min(parts[i])))+sorted(
        set(range(7))-{r}-g[r],key=lambda i:min(parts[i]))
    assert sum(map(len,parts))==60 and sorted(perm)==list(range(7))

    def at(p,i):
        return P.block[walk(p)[(1-i)%6]]

    def entry(p):
        i,b = next((i,at(p,i)) for i in range(6) if at(p,i) not in P.terminals)
        return f'({p},{i},{min(map(k.get,P.down[b]))},{min(map(k.get,P.up[b]))})'

    def group(j):
        S=parts[j]
        seen={min(S)}
        path=[min(S)]
        while len(seen)<len(S):
            u=min(p for p in S-seen if near(p)&seen)
            path.append(u)
            seen.add(u)
        return [entry(p) for p in reversed(path)]

    def pin(j,b):
        p,i = min((p,i) for p in parts[j] for i in range(6) if at(p,i)==b)
        return f'({p},{i})'

    def contacts(j):
        out = []
        for t in sorted(g[j],key=perm.index):
            b, = links[j]&links[t]
            out.append(f'({perm.index(t)},{pin(j,b)},{pin(t,b)})')
        return out

    return [[task(j) for j in perm] for task in (group,contacts)]


def body16(j, v, view):
    name='Sample16'+chr(65+j)
    groups,sheet = chambers(view)
    out=header('SevenCheck', name+'DAG')
    out+=['namespace '+name, 'open Census16','']

    def cases(tag,ty,rows):
        out.append('def '+tag+' : '+ty+' := fun i => match i.val with')
        for u,ys in enumerate(rows):
            out.append('  | '+(str(u) if u<6 else '_')+' => ['+', '.join(ys)+']')
        out.append('')

    cases('chunks','Groups '+str(view[0].n),groups)
    cases('seams','Sheet',sheet)
    sig='('+','.join(map(str,v['signature']))+')'
    out += [f'''theorem groups : GroupsCheck chunks shape order mesh.block := by
  unfold GroupsCheck
  decide +kernel

theorem edges : ContactCheck chunks seams mesh.block := by
  unfold ContactCheck
  decide +kernel

theorem classified : HasRow16 shape.toFinset {sig} := by
  apply from_table optimal fits listing law trace groups edges
  · unfold RootHere
    decide +kernel
  · decide +kernel''', '', 'end '+name]
    emit(name+'Map',out)


def motion16(j,v,T):
    from lattice_types import motions
    from lean_catalogue8 import pose
    name = 'Sample16'+chr(65+j)
    out = header('CheckedMotions',name+'Map')
    out += ['namespace '+name,'open Census16','']
    if j<11:
        out.append('theorem symmetry : HasLabel shape.toFinset plain := by')
        if j in (1,6):
            out += ['  apply no_motion optimal','  · decide +kernel',
                    '  · decide +kernel','  · decide +kernel']
        else:
            out += ['  exact plain_else classified (by decide) (by decide)']
    else:
        (turn,mirror), = motions(set(T)).keys()-{(0,0)}
        f=pose((motions(set(T))[turn,mirror],turn,mirror))
        label='reflection' if mirror else 'rotation'
        check='reflect_test' if mirror else 'rotate_test'
        out += [f'def witness : Pose := {f}', '',
                f'theorem symmetry : HasLabel shape.toFinset {label} := by',
                f'  apply {check} (g:=witness) optimal',
                '  · rfl' if mirror else '  · exact ⟨rfl,rfl⟩',
                '  · decide +kernel']
    out += ['', 'end '+name]
    emit(name+'Sym',out)


def all16():
    names=['Sample16'+chr(65+j) for j in range(15)]
    out=header('PairMenu16',*(n+'Sym' for n in names))
    out+=['namespace Types16','open World Census16','',
          'def representatives : List (List Pt) :=',
          '  ['+',\n   '.join(s+'.shape' for s in names)+']','',
          'theorem witnesses : List.Forall₂ (fun t L => IsPair L.toFinset t)',
          '    listedPairs representatives := by']
    for tag in names:
        out+=['  refine .cons ⟨'+tag+'.classified,'+tag+'.symmetry⟩ ?_']
    out+=['  exact .nil','', 'end Types16']
    emit('SixteenWitnesses',out)


def main():
    for j,v in enumerate(selected()):
        view,cells = instance(j,v)
        body16(j,v,view)
        motion16(j,v,cells)
    all16()


if __name__ == '__main__':
    check(main)
