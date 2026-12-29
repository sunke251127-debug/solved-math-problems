"""Reconstruct the four-port star of order twelve and its Lean certificates.

Run without --write to verify the checked-in files. Only finite certificates
are emitted. The geometric necessity and converse are proved in Lean.
"""
import argparse
from pathlib import Path
from itertools import combinations, product
from functools import cache
from lean_join import Hub, Strip, Posts, Core, at_post, tails, bump, records, moved
from lean_nine_ends import start, arr
from lean_leaves import models
from lean_shapes import transforms, pose
from lattice import canon

POSTS = 'ABCD'
SEAT = ['postA', 'postB', 'postC', 'south4']
B = models(Core, Strip)
HERE = Path(__file__).resolve().parents[1]
OUTPUT = {}


def save(name, lines):
    src = '\n'.join(lines + ['', 'end Hex.Honey.Grow', ''])
    src = src.replace('code/lean_five.py', 'code/lean_star12.py')
    assert name not in OUTPUT
    OUTPUT[name] = src


@cache
def sides():
    old = Posts.get('D')
    try:
        Posts['D'] = ((0,-1),4)
        return [at_post(6,s) for s in POSTS]
    finally:
        if old is None:
            del Posts['D']
        else:
            Posts['D'] = old


def post():
    L, M = sides()[3]
    out = start('HubSelect','FourPosts','Tails6') + records('side6D',L)
    out += ['def side6Dcode : List Mark := '+arr(M),'',
            'theorem side6D_pass : PostTest south4 add6 side6D :=',
            '  post_of_review (K:=side6Dcode) (by decide +kernel)']
    save('Post6D', out)

from lean_pivots import geometry
from lean_join import front, port, points, turn


@cache
def arm_ids():
    return [[i for i,m in enumerate(M) if m.startswith('.save')] for _,M in sides()]


def top(*modules):
    return start(*modules) + ['open Finset','']


def sleeves():
    ids = sorted(set(sum(arm_ids(),[])))
    for part, ofs in enumerate(range(0,len(ids),6)):
        ls = top('SpokeTable',f'Arms6G{part}')
        for i in ids[ofs:ofs+6]:
            nm=f'Arm6x{i}'
            geom,(P,L,_,_),sx,sy=geometry(nm, list(front)+tails(6)[0][i])
            a,=[a for a in P.terminals if {(x+sx,y+sy) for x,y in front}<=P.inter[a]]
            T=sorted((x-sx,y-sy) for x,y in P.inter[a])
            assert len(T)==4 and a not in P.sources
            ls+=['namespace '+nm,'',geom[geom.index('private theorem data_ok'):].rstrip(),
                '', 'def incoming4 : List Pt := '+points(T), '',
                'theorem sleeve : WitnessSocket basePair.toFinset add6row'+str(i)+'.toFinset true := by',
                '  refine data_ok.sleeve (X:=incoming4) ?_ ?_ ?_',
                '  · decide +kernel','  · decide +kernel',
                '  apply data_ok.socket_end (i:='+str(L.index(a))+')',
                '  · decide +kernel','  · decide +kernel',
                '  · unfold QuotientData.Hits','    decide +kernel',
                '  · unfold simple','    decide +kernel','','end '+nm,'']
        save(f'Sleeve12g{part}',ls)


def seed():
    geom,(P,L,_,_),sx,sy=geometry('Seed12',B)
    out = top('FourStart')+[geom.rstrip(),'']
    for j,s in enumerate([Strip[i] for i in (0,2,3,1)]):
        a,=[a for a in P.terminals if {(x+sx,y+sy) for x,y in port(*s)}==P.inter[a]]
        ps=SEAT[j]
        out+=[f'private theorem slot{j} : StartSite mesh.patch cells.toFinset {ps} := by',
            f'  apply data_ok.start_site (i:={L.index(a)})',
            f'  · apply mesh.socket_at (s:={ps}) data_ok.layout',
            '    · decide +kernel','    · decide +kernel',
            '    · unfold QuotientData.Hits','      decide +kernel',
            '  · unfold simple','    decide +kernel','  · decide +kernel',
            '  · unfold QuotientData.SpokeTest QuotientData.SplitCell',
            '    decide +kernel','']
    out+=['theorem initial : StarStart := by',
        '  apply data_ok.seed','  · decide +kernel',
        '  · unfold QuotientData.SplitCell','    decide +kernel',
        '  intro s m',
        '  simp only [starSites,List.mem_cons,List.not_mem_nil,or_false] at m',
        '  rcases m with rfl|rfl|rfl|rfl']+[f'  · exact slot{i}' for i in range(4)]
    out+=['','end Seed12']
    save('Seed12',out)

from lean_long_frames import mask
from lean_joint_frames import token
from terminal import closed


@cache
def labels():
    # C and D use the reflected labels of A. With this convention the
    # half turn and both mirrors act by ordinary permutations of slots.
    ws = [u for u,_ in sides()]
    ref = [sorted(moved(p, ((0,0),3,True)) for p in X) for X in ws[0]]
    ids = [ref.index(sorted(Y)) for Y in ws[2]]
    return [list(range(13)),list(range(13)),ids,ids]


def pane(k,j):
    return 'branch12'+POSTS[k]+str(j)


def boards():
    loads = [f'Sleeve12g{i}' for i in range(4)]
    for k,s in enumerate(POSTS):
        ps=SEAT[k]
        X,_ = sides()[k]
        out=top('StarPairs',*loads)
        bn='pieces12'+s
        for j,arm in enumerate(X):
            out+=[f'def {pane(k,j)} : Panel := ⟨turned {ps} add6row{arm_ids()[k][j]},'+
                  f'{labels()[k][j]},{mask(arm)},{mask(closed(arm))}⟩']
        out+=['',f'def {bn} : List Panel := '+arr(pane(k,j) for j in range(13)), '',
              f'theorem listed12{s} : {bn}.map Panel.cells=side6{s} := by decide +kernel','',
              f'private theorem regular12{s} : ∀ x ∈ {bn}, x.facts hubCells {ps} 22 := by',
              '  unfold Panel.facts Panel.ok','  decide +kernel','',
              f'private theorem attached12{s} : StarBoard {ps} {bn} := by',
              f'  unfold {bn}']
        out += [f'  refine StarBoard.add Arm6x{i}.ready Arm6x{i}.sleeve ?_' for i in arm_ids()[k]]
        out+=['  simp [StarBoard]', '',
              f'theorem positive12{s} : ∀ x ∈ {bn}, StarPanel {ps} x :=',
              f'  fun x h => ⟨regular12{s} x h,attached12{s} x h⟩']
        save('Pieces12'+s, out)

from lean_wide_frames import mixed


def index_desk():
    mods = ['Pieces12'+k for k in POSTS]
    out=top('StarMinimum',*mods)+[
        'namespace Star12','','def desk : Desk12 := ⟨pieces12A,pieces12B,pieces12C,pieces12D⟩','',
        'theorem boards : desk.Approved := ⟨positive12A,positive12B,positive12C,positive12D⟩',
        'theorem stocks : desk.Lists := ⟨listed12A,listed12B,listed12C,listed12D⟩','']
    pairs=[]
    for i,j in combinations(range(4),2):
        s,t=POSTS[i],POSTS[j]
        U,V=sides()[i][0],sides()[j][0]
        pairs.append(f'matrix{s}{t}')
        table=[arr(token(x,y) for y in V) for x in U]
        out += [f'private def proof{s}{t} : List (List (ℕ × ℕ)) := [',
                '  '+',\n  '.join(table)+']','',
                f'private theorem matrix{s}{t} : Desk12.ExactPair pieces12{s} pieces12{t} :=',
                f'  Desk12.certified_exact (K:=proof{s}{t}) (by decide +kernel)','']
    out += ['theorem all_pairs : desk.Exhaustive := ⟨'+','.join(pairs)+'⟩','','end Star12']
    save('StarGrid',out)
    out=top('StarGrid')+['namespace Star12','']
    for ns,g,mp in [('Half',(3,False),'BADC'),('Swap',(0,True),'DCBA'),('Cross',(3,True),'CDAB')]:
        p='⟨0,'+str(g[0])+','+str(g[1]).lower()+'⟩'
        out += [f'private theorem use{ns} : desk.By{ns} {p} := by','  constructor',
                '  · apply keeps_of_aligned','    decide +kernel']
        for s,t in zip(mp,POSTS):
            out+=[f'  · exact follows_of_move (g:={p}) (L:=pieces12{s}) (R:=pieces12{t}) (by decide +kernel)']
        out+=['']
    out+=['theorem normalized : desk.Normalizes := ⟨useHalf,useSwap,useCross⟩','','end Star12']
    save('StarIsometries',out)


def orbit4(v):
    a,b,c,d=v
    return (v, (b,a,d,c), (d,c,b,a), (c,d,a,b))


def lib(q):
    return tuple(labels()[j][i] for j,i in enumerate(q))


def good_pairs(i,j):
    return [(x,y) for x,U in enumerate(sides()[i][0]) for y,V in enumerate(sides()[j][0])
            if not bump(U,V)]


@cache
def candidates():
    p = {k:set(good_pairs(*k)) for k in combinations(range(4),2)}
    out = []
    for a,d in good_pairs(0,3):
        for b,c in good_pairs(1,2):
            row = (a,b,c,d)
            if all((row[i],row[j]) in allowed for (i,j),allowed in p.items()):
                out.append(row)
    assert len(out)==200
    return out


def shape(q):
    return B+sum([sides()[j][0][i] for j,i in enumerate(q)],[])


def family():
    keep=[q for q in candidates() if lib(q)==min(orbit4(lib(q)))]
    assert len(keep)==55
    assert {canon(shape(q)) for q in candidates()}=={canon(shape(q)) for q in keep}
    return keep


def classify():
    keep = family()
    keys = [mixed(shape(q)) for q in keep]
    assert len(set(keys))==len(keys)
    out=top('StarGrid','StarCatalogue')+['namespace Star12','',
        'def keys : List ℤ := '+arr(map(str,keys)),'',
        'theorem exact_keys : desk.shapes.map shortKey=keys := by decide +kernel','',
        'theorem distinct : keys.Nodup := by decide +kernel','',
        'theorem count_labeled : desk.candidates.length=200 := by decide +kernel','',
        'end Star12']
    save('StarKeys',out)
    print('Four-armed star: 200 labelled, 55 inequivalent, 55 different keys')

def moments(S):
    def sq(x,y):
        return x*x-y*y, y*(2*x+y)
    n=len(S)
    X,Y=map(sum,zip(*S))
    a=b=c=d=0
    for x,y in S:
        x,y=n*x-X,n*y-Y
        u,v=sq(*sq(x,y))
        a+=u
        b+=v
        c+=x**3-3*x*y*y-y**3
        d+=3*x*y*(x+y)
    return (a*a+a*b+b*b)%2147483618, int(a*b*(a+b)==0), int(c==0 and d==0)

def measure():
    data = [moments(shape(q)) for q in family()]
    key = [t[0] for t in data]
    assert len(set(key))==55 and sum(t[1] for t in data)==0 and sum(t[2] for t in data)==10
    out=top('StarGrid','RawAnalysis')+['namespace Star12','open Quartic','',
        'def values : List ℤ := '+arr(map(str,key)),'',
        'theorem signs : Measured desk.shapes values 0 10 :=',
        '  directly_measured ⟨0,3,false⟩ (by decide +kernel)','',
        'theorem unique_values : values.Nodup := by decide +kernel','',
        'end Star12']
    save('StarMoments',out)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--dev',action='store_true',help=argparse.SUPPRESS)
    opt = parser.parse_args()
    post()
    sleeves()
    seed()
    boards()
    index_desk()
    classify()
    measure()
    folder = HERE / 'formal'
    if not opt.dev:
        folder /= 'twelve'
    for name, src in OUTPUT.items():
        path = folder / (name+'.lean')
        if opt.write:
            path.write_text(src,encoding='utf8',newline='\n')
        if path.read_text(encoding='utf8') != src:
            raise ValueError(name)
    print(len(OUTPUT), 'Lean files checked')


if __name__ == '__main__':
    main()
