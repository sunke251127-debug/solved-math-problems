"""Order-ten witnesses from coordinates, with independently checked spectra.

Use --pivots to reproduce the search input for order16.cpp. The output
permutations below are hints for smaller proof DAGs, with no effect on
the coverage test or the statement proved for any row.
"""
from pathlib import Path
import json
import sys

from lean_centre12 import check, save
from lean_sixteen import certify_spectrum, header as base_header

ROOT = Path(__file__).resolve().parents[1]
PIVOTS = [
    [3,13,7,27,32,42,38,8,41,39,10,35,12,31,11,5,25,37,18,0,20,21,15,22,33,34,28,4,16,23,36,24,29,1,9,2,30,19,6,26,40,17,14],
    [37,10,5,23,15,27,12,13,34,9,36,26,35,22,16,32,21,17,0,14,18,33,25,4,20,11,7,30,31,2,28,6,24,8,29,3,1,19],
    [47,24,64,30,54,34,28,14,45,52,17,60,20,51,44,19,15,43,27,39,40,58,57,22,11,7,18,33,37,26,59,23,5,29,63,35,48,56,53,46,61,31,9,6,41,36,42,10,12,66,0,2,4,25,38,32,1,65,16,50,3,21,13,55,8,62,49],
    [21,41,30,48,34,15,23,42,35,18,50,22,44,16,36,45,25,38,53,31,20,27,13,12,7,4,55,3,37,17,0,8,11,24,2,10,1,43,9,19,51,6,14,5,49,52,28,32,33,39,54,46,29,56,47,40,26,57],
    [34,30,60,51,45,39,52,47,21,63,33,15,44,50,24,17,22,58,43,32,31,42,12,38,19,14,9,41,20,5,16,11,23,1,2,56,29,57,0,59,10,35,46,53,61,40,48,18,64,28,26,54,37,36,13,27,8,6,3,7,62,25,55,49,65,4],
    [42,9,28,19,5,16,32,38,13,7,4,39,30,26,25,11,23,21,18,1,35,3,24,2,0,22,17,12,34,36,8,37,31,20,27,40,41,14,33,15,10,29,6,43],
    [20,29,43,33,15,51,9,27,61,1,28,18,3,4,44,6,62,17,52,60,14,42,2,50,58,16,0,13,40,24,49,31,57,25,47,38,55,22,5,30,36,54,35,53,21,34,45,7,37,23,59,10,12,11,48,32,8,26,39,41,56,19,46],
    [50,6,3,9,40,34,5,20,23,2,33,39,19,49,38,48,32,8,24,0,45,4,30,14,15,18,37,21,31,29,1,47,26,22,25,17,44,11,46,16,28,12,13,10,36,35,27,42,41,7,43],
    [41,48,6,33,4,8,20,47,1,5,0,50,43,13,26,10,35,42,3,14,49,11,21,34,22,27,53,7,31,36,52,32,23,45,28,38,55,44,18,15,24,16,37,51,12,2,25,54,30,19,40,17,39,46,9,29,56],
    [59,33,41,49,25,42,31,20,13,57,2,16,21,27,43,50,32,28,15,26,10,18,19,60,17,40,5,1,4,61,48,7,3,51,0,58,44,39,30,24,56,54,35,6,34,23,29,45,52,38,36,55,14,47,22,46,53,8,11,12,37,9],
    [46,22,53,18,28,38,37,11,8,23,47,15,54,48,39,7,10,40,34,56,33,0,29,55,24,12,27,62,52,45,21,31,43,26,50,60,16,42,9,49,14,41,30,13,19,17,58,6,35,36,57,3,5,1,32,4,25,59,20,2,51,61,44],
    [5,11,17,46,57,25,38,8,37,45,53,13,48,31,41,26,58,30,36,34,4,35,55,23,52,47,29,33,24,18,6,14,22,21,39,20,3,0,12,40,1,54,7,2,56,27,49,59,42,43,32,10,50,60,28,51,16,61,44,19,15,9],
    [40,32,47,24,16,11,46,20,41,17,49,33,25,5,48,29,34,28,21,51,42,23,8,13,36,38,44,15,53,10,14,45,9,39,55,35,26,30,31,18,12,7,4,27,22,50,6,19,2,52,43,54,0,37,3,1],
    [56,38,46,18,48,40,59,24,30,22,45,4,7,12,37,5,9,54,36,16,34,53,21,35,3,29,0,33,8,20,2,17,55,23,47,31,57,39,41,26,58,15,49,13,25,1,10,52,28,19,32,44,62,51,43,14,11,6,61,27,50,42,60],
    [14,56,9,3,34,45,8,20,47,58,29,33,2,21,35,44,0,55,18,22,15,23,62,7,53,13,27,17,42,43,12,32,54,64,5,40,28,19,51,48,37,60,30,24,46,36,57,25,59,38,49,39,1,31,61,26,50,52,41,6,11,16,10,4,63],
    [43,51,36,38,23,18,26,10,22,7,45,4,54,5,42,35,49,3,34,25,21,31,15,48,6,30,1,29,0,20,16,2,50,17,27,37,44,19,53,52,13,46,56,24,40,41,33,32,8,57,28,11,39,47,55,14,9,12],
    [5,3,37,6,46,16,28,48,29,4,38,36,2,45,23,27,17,11,39,47,30,1,24,18,49,12,0,41,32,9,35,44,20,7,21,54,26,43,34,22,53,15,42,33,51,10,25,14,19,52,13,40,8,31,50],
    [0,3,57,4,47,6,41,14,2,8,1,53,23,16,15,27,21,12,51,35,43,36,49,19,42,17,34,48,31,5,30,26,20,22,37,44,28,7,24,10,50,38,52,45,13,46,39,56,11,9,40,32,33,54,25,29,18,55],
    [22,29,15,19,0,35,12,36,18,4,42,32,27,9,40,34,44,6,30,24,3,7,5,28,38,2,23,37,1,21,20,16,13,10,39,17,25,31,14,41,11,33,26,8,43],
    [11,15,47,57,9,24,40,28,12,10,23,56,46,39,45,55,38,27,54,7,32,53,22,37,31,44,36,30,26,29,21,51,6,20,34,25,14,50,8,19,2,17,42,4,0,18,35,43,16,52,13,48,3,1,5,41,33,49],
    [31,41,1,50,19,32,42,25,52,7,13,8,44,3,22,35,17,37,54,53,34,2,9,14,4,45,20,26,10,55,21,46,16,36,33,51,43,27,30,18,29,57,0,23,38,28,56,47,39,24,48,6,58,12,49,40,59,15,5,11],
    [35,19,13,23,7,41,49,18,4,33,8,39,46,38,5,32,3,31,22,27,10,44,17,1,6,43,28,26,16,45,11,0,2,12,34,47,24,40,48,42,20,14,9,36,37,30,25,51,52,29,15,21,50],
    [10,46,6,2,7,37,3,28,15,48,21,29,16,38,36,27,45,12,22,39,30,0,17,13,49,47,41,33,1,23,26,51,19,52,32,25,44,42,53,34,20,35,14,24,43,4,54,8,18,40,11,50,9,5,31],
    [50,42,21,15,25,34,7,20,3,10,36,8,54,44,43,35,4,52,41,53,6,19,33,1,9,2,49,5,31,39,38,47,24,30,18,22,0,27,45,28,26,46,16,37,29,23,48,40,51,11,13,17,14,32,12],
    [55,4,45,21,8,12,10,38,44,36,53,42,25,19,34,51,27,1,23,3,17,15,28,50,29,0,7,14,49,33,24,2,48,30,18,41,57,40,56,32,31,47,9,13,22,5,39,54,26,11,46,37,6,20,16,35,43,52],
    [51,13,42,2,7,18,8,32,53,33,43,25,41,3,19,0,31,50,26,29,20,52,30,34,54,44,21,14,4,9,35,47,27,58,39,10,38,24,46,57,17,1,56,48,22,6,15,12,37,28,11,59,5,23,49,36,40,16,55,45],
    [14,49,20,24,33,39,36,4,52,7,19,42,41,35,50,8,1,6,22,31,44,17,28,29,46,37,30,16,10,21,27,2,26,43,25,3,15,5,45,0,11,12,40,51,13,34,23,48,38,32,9,47,18],
    [34,20,17,54,44,23,7,30,3,12,49,6,2,19,40,43,51,31,38,33,24,26,53,27,9,37,57,4,47,13,22,25,8,55,36,5,21,1,45,35,46,56,0,15,28,18,48,39,32,16,42,11,52,14,41,50,10,29],
    [3,32,8,13,2,51,42,18,33,53,7,43,25,31,19,41,50,57,21,16,48,38,27,36,46,6,12,23,15,56,40,11,49,59,34,1,26,54,52,0,29,20,30,45,37,47,39,24,17,28,22,58,5,44,55,10,14,9,35,4],
    [13,37,17,44,23,54,7,10,34,51,15,3,6,42,33,2,41,32,27,49,28,48,14,21,0,12,16,29,43,22,26,35,50,36,31,24,30,18,53,1,52,19,25,38,8,45,55,39,20,4,11,46,56,47,9,40,57,5],
    [11,43,8,51,14,35,9,42,6,48,31,10,39,30,46,21,0,27,54,36,17,49,25,41,5,15,33,20,3,44,7,52,34,40,47,2,4,32,16,22,1,55,26,18,50,28,37,45,12,53,29,38,13,23,24,19],
    [3,42,5,36,6,2,4,52,17,41,51,23,35,40,34,16,1,49,20,27,48,32,47,15,28,39,24,22,12,33,8,9,50,21,31,14,19,25,0,26,45,10,29,18,37,43,13,46,38,11,30,7,44],
    [26,41,45,20,33,55,53,30,25,44,40,19,39,36,29,24,14,35,16,15,54,5,17,11,32,8,34,10,28,13,52,7,9,12,6,2,3,23,4,51,0,50,48,1,22,31,38,43,27,46,49,42,47,21,18,37],
    [65,55,31,48,36,47,39,23,53,26,18,62,21,34,50,43,16,37,59,30,32,14,11,12,6,42,8,15,5,29,20,40,3,9,61,7,41,4,28,57,25,58,13,45,10,51,0,1,63,2,33,38,52,44,60,46,22,35,27,54,17,64,24,56,19,66,49],
    [60,20,45,52,11,10,14,62,31,50,43,7,6,8,24,35,59,30,51,12,61,15,44,17,13,9,49,42,23,19,34,58,29,48,22,41,5,56,26,46,39,32,54,1,40,47,3,25,57,18,37,16,4,38,0,2,33,55,21,28,36,53,27],
    [7,35,3,15,26,21,9,32,36,25,11,5,31,19,13,40,18,30,0,24,14,39,28,22,8,17,27,1,4,16,34,20,37,12,33,29,10,6,2,38,23],
    [2,26,16,40,6,34,42,33,10,5,39,25,17,27,0,22,11,41,21,43,36,20,7,13,29,12,1,35,44,28,18,47,24,45,15,30,23,38,4,19,32,9,14,48,8,3,37,31,46],
    [42,32,2,50,14,6,31,10,22,49,3,7,41,33,15,43,12,34,27,0,28,51,23,52,16,20,47,26,39,57,21,48,58,40,1,25,55,18,54,37,30,29,45,17,35,13,24,36,53,19,44,11,5,8,46,9,56,38,4],
    [13,21,25,47,39,57,38,55,4,8,10,45,19,43,6,2,52,35,34,0,14,22,28,30,54,16,26,41,49,15,31,12,42,51,33,32,27,29,1,50,23,17,18,36,53,44,37,56,24,7,11,3,9,46,5,20,48,58,40]
]


def samples():
    cases = json.loads((ROOT/'data/books10.json').read_text('utf8'))['trees']
    plain = [(t,'C1',t['types']['C1']) for t in cases]
    more = [(t,s,x) for t in cases for s,x in t['types'].items() if s!='C1']
    assert len(plain)==32 and len(more)==7
    return plain+more


def make_name(j):
    return f'TreeTen{j+1:02d}'


def head(*imports):
    return [s.replace('code/lean_sixteen.py', 'code/lean_ten_trees.py')
            for s in base_header(*imports)]


def emit(name, lines):
    save('lean_ten_trees',name,lines)


def parts(view):
    from lattice import walk,near
    P,order,_,_ = view
    k = {j:i for i,j in enumerate(order)}
    groups=sorted(P.other, key=lambda a:(len(a), min(a)))
    links=[set().union(*(P.faces[p] for p in g)) for g in groups]
    sharing = {b for b in P.terminals if sum(b in t for t in links)>1}
    closed = sorted(set().union(*(P.inter[b] for b in P.terminals)))
    assert 3 <= len(groups) <= 5 and len(closed)==38+2*len(groups)

    def at(p,i):
        return P.block[walk(p)[(1-i)%6]]

    def entry(p):
        if len({at(p,i) for i in range(6)})>1:
            j = next(i for i in range(1,6) if at(p,i)!=at(p,0))
            return f'({p},{j},0,0)'
        i,b = next((i,at(p,i)) for i in range(6) if at(p,i) not in P.terminals)
        return f'({p},{i},{min(map(k.get,P.down[b]))},{min(map(k.get,P.up[b]))})'

    def group(S):
        seen={min(S)}
        path=[min(S)]
        while len(seen)<len(S):
            u=min(p for p in S-seen if near(p)&seen)
            path.append(u)
            seen.add(u)
        return [entry(p) for p in reversed(path)]

    return closed, [group(s) for s in groups], [
        [str(j) for j in sorted(k[x] for x in sharing&t)] for t in links]


def map_book(name,case,view,reps):
    from lean_ledgers import vec,word
    from lean_shapes import points
    closed,cells,rows=parts(view)
    w,b = reps[case['index']-1]
    out=head('RecognizeTen',name+'DAG')
    out+=['namespace '+name,'open Books','']
    n,m = len(w),view[0].n
    assert n==len(cells)

    def tab(tag,ty,rows):
        out.append(f'def {tag} : {ty} {n} {m} := fun i => match i.val with')
        for u,ys in enumerate(rows):
            out.append('  | '+(str(u) if u<n-1 else '_')+' => ['+', '.join(ys)+']')
        out.append('')

    tab('chunks','Patches',cells)
    tab('labels','Readers',rows)
    out += [f'def outside : List Pt := {points(closed)}','',
            f'def frame : Books.Frame := ({vec(w)},{word(b)})','',
            '''theorem verified : Books.Tagged chunks shape outside order mesh.block := by
  unfold Books.Tagged
  decide +kernel

theorem decoded : SharedCheck chunks mesh.block labels := by
  unfold SharedCheck
  constructor
  · decide +kernel
  intro i
  constructor
  · revert i
    decide +kernel
  revert i
  decide +kernel

theorem classified : Exhibits shape.toFinset frame := by
  apply from_grid optimal fits listing law trace verified decoded
  · decide +kernel
  · decide +kernel''', '', 'end '+name]
    emit(name+'Map',out)


def symmetry(j,s,T):
    from lattice_types import motions
    from lean_catalogue8 import pose
    name=make_name(j)
    out=head('TreeTenTests',name+'Map')
    out+=['namespace '+name,'open Books Census16','']
    if j<32:
        assert s=='C1'
        out.append('theorem symmetry : HasLabel shape.toFinset plain := by')
        if j+1 in (4,6,30):
            out += ['  apply no_symmetry optimal','  · decide +kernel',
                    '  · decide +kernel','  · decide +kernel']
        else:
            out += ['  exact necessarily_plain classified (by decide +kernel)',
                    '    (by decide +kernel) (by decide +kernel)']
    else:
        d=motions(set(T))
        (turn,mirror), = d.keys()-{(0,0)}
        action=pose((d[turn,mirror],turn,mirror))
        kind={'Cs-exchange':'reflection','Cs-preserve':'still','C2-edge':'rotation'}[s]
        out += [f'def witness : Pose := {action}', '',
                f'theorem symmetry : HasLabel shape.toFinset {kind} := by']
        if mirror:
            swap='true' if s=='Cs-exchange' else 'false'
            out += [f'  exact mirror_sample (b:={swap}) (g:=witness) optimal rfl rfl',
                    '    (by decide +kernel)']
        else:
            out += ['  exact half_sample (g:=witness) optimal ⟨rfl,rfl⟩ (by decide +kernel)']
    out+=['','end '+name]
    emit(name+'Sym',out)


def overview():
    names=[make_name(j) for j in range(39)]
    out=head('BookMenu',*(n+'Sym' for n in names))
    out+=['namespace TenTrees','open Books','',
          'def examples : List (List Pt) :=',
          '  ['+',\n   '.join(n+'.shape' for n in names)+']','',
          'theorem checks : List.Forall₂ (fun t L => Describes L.toFinset t)',
          '    bookPairs examples := by']
    for name in names:
        out+=['  refine .cons ⟨'+name+'.classified,'+name+'.symmetry⟩ ?_']
    out+=['  exact .nil','', 'end TenTrees']
    emit('TreeTenWitnesses',out)



def main():
    from lean_ledgers import groups
    reps=list(groups()[0].values())
    for j,(tree,sym,example) in enumerate(samples()):
        name = make_name(j)
        view,cells = certify_spectrum(name,example,10,PIVOTS[j],'lean_ten_trees')
        map_book(name,tree,view,reps)
        symmetry(j,sym,cells)
    overview()


if __name__=='__main__':
    if sys.argv[1:] == ['--pivots']:
        from pivot_input16 import problem
        for _,_,sample in samples():
            problem(sample['cells'])
    else:
        check(main)
