"""Produce the five finite certificates for the coordinate-level Lean induction.
Run without --write to check the distributed file. Python is not in the proof
kernel's trust base. Its finite proposals must meet all theorems in Tile.lean.
"""
from chain import unit
from lattice import *
from lean57 import shelling,digit_list
import argparse,sys
sys.path.insert(0,str(ROOT/'previous'))
from family import construction

def pt(v):
    x,y=v
    assert y%3 and (x-1-(y+1)//3)%2==0
    return (x-1-(y+1)//3)//2,(y+1)//3

def phys(p,b):
    a,c=p
    return 2*a+c+1,3*c+(1 if b else -1)

def moving(p,u,v,swapped=False):
    S,g,_=construction(p)
    assert S==unit(p)
    if swapped:
        S={(b,a) for a,b in S}
        g={k:{((a+b)//2,(3*a-b)//2) for a,b in W} for k,W in g.items()}
    return {(a+u,b+v) for a,b in S},{k:{(a+2*u+v,b+3*v) for a,b in W} for k,W in g.items()}

def put(p):
    add=p==35
    if add:
        S,g=moving(3,8,-1)
        W,j=moving(2,3,0,True)
        g['A0']|=j.pop('A1')
        g.update({'s'+k:r for k,r in j.items()})
        S|=W
        out=(13,-2); k=4
    else:
        S,g=moving(p,-3*(p-2)-2,1)
        out=(0,0);k=p
    pm={phys(z,True):phys(z,False) for z in {out,O}}
    P=Poset(S)
    assert len(g)==P.n and {frozenset(X) for X in g.values()}==set(P.blocks)
    assert all(b in P.g[a] for a,b in pm.items())
    if p==2:
        # Also match the lower inlet used by the reflected extension.
        pm[phys((-2,-2),True)]=phys((-3,-1),False)
        assert pm[(-5,-5)]==(-6,-4) and (-6,-4) in P.g[(-5,-5)]
    rem=P.g.keys()-pm.keys()-set(pm.values())
    pm.update(perfect({x:P.g[x]&rem for x in rem}))
    assert len(pm)*2==len(P.g)
    names={x:t for t,vs in g.items() for x in vs}
    assert all(names[x]==names[y] for x,y in pm.items())
    e={(names[x],names[y]) for x in pm for y in P.g[x] if names[x]!=names[y]}
    order=[]
    while len(order)<len(g):
        available=sorted(i for i in g.keys()-set(order) if all(x in order for x,y in e if y==i))
        assert available
        order.extend(available)
    num={x:i for i,x in enumerate(order)}
    if add:assert names[phys(O,True)]=='sG0'
    assert names[phys(out,True)]=='G1'
    seeds=sorted(num[x] for x in g if not any(y==x for z,y in e) and x!='sG0')
    assert len(seeds)==k
    arrows=sorted((num[x],num[y]) for x,y in e)
    tagged={t:k for t in order}
    alt={t:(num[t]+2,)*2 for t in order}
    positions=[]
    if p==2:return S,pm,names,order,num,seeds,arrows,tagged,alt,positions,[]
    def assign(s,t,l,r):
        assert tagged[t]==k
        tagged[t]=s; alt[t]=(l,r)
    for t in range(2):
        for v in 'GXYZA':
            assign(t,v+str(t),int(v in 'ZA'),int(v in 'YZA'))
        positions.append(('Y'+str(t),)*2)
    center=num['C']+2
    for t in range(1,(3 if add else k)-1):
        u,v='T'+str(t),'B'+str(t)
        assign(1+t,u,0,center);assign(1+t,v,center,1)
        positions.append((u,v))
    if add:
        a=num['sG0']+2
        assign(3,'sG1',0,a);assign(3,'sA0',a,1)
        for t in ['sX0','sY0','sY1','sZ0']:assign(3,t,a,a)
        positions.append(('sG1','sA0'))
        path=['sG0','sX0','sY0','sZ0','A0']
    else:path=[t+'0' for t in 'GXYZA']
    assert len(positions)==k
    for i in range(k):
        for b in [0,1]:
            for x,y in e:
                z=lambda v:alt[v][b] if tagged[v]==i else num[v]+2
                u,v=z(x),z(y)
                assert u==0 or v==1 or u==v or (u,v) in ((num[x]+2,num[y]+2),
                    (num[path[0]]+2,num[path[-1]]+2)),(i,b,x,y,u,v)
    return S,pm,names,order,num,seeds,arrows,tagged,alt,positions,path

O=(0,0)
def key(p):
    q,r=p
    assert -20<=q<20 and -8<=r<8
    return (q+20)*16+r+8

def data(p):
    S,pm,names,order,num,seeds,arrows,tagged,alt,pos,path=put(p)
    X=sorted(pm,key=lambda x:(num[names[x]],x))
    Y=[pm[x] for x in X]
    block=[num[names[x]] for x in X]
    h,n,m,d,k=len(S),len(X),len(order),len(arrows),len(seeds)
    T=shelling(S)
    side={}
    for i,c in enumerate(T):
        vs=walk(c)
        for a in range(6):
            u,v=vs[a],vs[(a+1)%6]
            if black(v):u,v=v,u
            side[i,a]=(X.index(u),Y.index(v))
    witness={e:t for t,e in side.items()}
    def point(i,p):return key(pt(p))*2+int(i)
    vt=[0]*(max(point(i,v) for i,F in enumerate([Y,X]) for v in F)+1)
    for i,F in enumerate([Y,X]):
        for j,v in enumerate(F):
            vt[point(i,v)]=j
            assert v==phys(pt(v),i)
    ft=[0]*(max(map(key,S))+1)
    for j,c in enumerate(T):ft[key(c)]=j+1
    starts=[];lengths=[]
    for j,c in enumerate(T):
        ds={u for u in range(6) if step(c,u) in T[:j]}
        starts.append(next((a for a in ds if (a-1)%6 not in ds),0));lengths.append(len(ds))
    lead=[block.index(b) for b in range(m)]
    def tree(rev):
        dist={v:0 for v in lead};q=lead[:];pr={v:v for v in q}
        for v in q:
            for i,j in sorted(witness):
                a,b=(j,i) if rev else (i,j)
                if b==v and a not in dist and block[a]==block[b]:
                    pr[a]=b;dist[a]=dist[b]+1;q.append(a)
        assert len(dist)==n
        return [(pr[i],dist[i],*witness[(pr[i],i) if rev else (i,pr[i])]) for i in range(n)]
    avail=[None]*d
    refs=[]
    for j,(i,t) in side.items():
        if block[i]==block[t]:
            refs.append(0);continue
        a=arrows.index((block[i],block[t]))
        refs.append(a);avail[a]=j
    out={}
    def add(key,values):out[key]=digit_list(list(values),False)
    def cols(keys,values):
        for label,v in zip(keys.split(),zip(*values)):add(label,v)
    def coord(label,S):cols(label+'X '+label+'Y',[(x+20,y+8) for x,y in S])
    coord('cell',T);coord('dark',map(pt,X));coord('light',map(pt,Y))
    add('ft',ft);add('vt',vt);add('start',starts);add('length',lengths)
    cols('startID endID',side.values())
    cols('pmFace pmSide',[witness[j,j] for j in range(n)])
    add('group',block);add('root',lead)
    cols('tree0 dist0 face0 side0',tree(False));cols('tree1 dist1 face1 side1',tree(True))
    add('edge',refs)
    cols('face side',avail);cols('fromE toE',arrows)
    add('slot',[tagged[t] for t in order])
    cols('choice0 choice1',[alt[t] for t in order])
    cols('first last',[(num[a],num[b]) for a,b in pos])
    add('path',[arrows.index((num[x],num[y])) for x,y in zip(path,path[1:])])
    add('seeds',seeds);add('which',[seeds.index(i) if i in seeds else 0 for i in range(m)])
    add('via',[next((j for j,(u,v) in enumerate(arrows) if v==i),0) for i in range(m)])
    return (h,n,m,d,k),order,out


HEADER="""import Insert
/-! Generated by code/tiles.py. Integer tables are packed in little endian.
The complete shape, vertex list, matching, quotient, propagation and variation
certificates are all recomputed in Lean's kernel from these bytes. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Hex.Honey.Cases
open Hex.Table
attribute [local instance 2500] Hex.Table.bounded

def encode (p : Pt) : ℕ := (p.1+20).toNat*16+(p.2+8).toNat
def pt (a b i : ℕ) : Pt := ((digit a i : ℤ)-20,(digit b i : ℤ)-8)
"""
def instance(p):
    (h,n,m,d,k),order,F=data(p)
    new=lambda x: F[x]
    name=f't{p}'
    def by(b):return f"(if rev then {F[b+'1']} else {F[b+'0']})"
    if p==2:F.update(first='0',last='0')
    body=f"""
-- Local variables in topological order: {' '.join(order)}
def {name} : Tile {h} {n} {m} {d} {k} where
  cell := fun i => pt {F['cellX']} {F['cellY']} i.val
  tag := fun p => digit {F['ft']} (encode p)
  atTag := fun p => ⟨(digit {F['ft']} (encode p)-1)%{h},Nat.mod_lt _ (by decide)⟩
  first := fun i => pick 5 {F['start']} i.val
  width := fun i => pick 5 {F['length']} i.val
  pt := fun i b => if b then pt {F['darkX']} {F['darkY']} i.val
    else pt {F['lightX']} {F['lightY']} i.val
  index := fun v => pick {n-1} {F['vt']} (encode v.2*2+(if v.1 then 1 else 0))
  idAt := fun j a b => pick {n-1} (if b then {F['startID']}
    else {F['endID']}) (6*j.val+a.val)
  mc := fun i => pick {h-1} {F['pmFace']} i.val
  md := fun i => pick 5 {F['pmSide']} i.val
  links := ⟨fun i => pick {m-1} {F['fromE']} i.val,fun i => pick {m-1} {F['toE']} i.val⟩
  group := fun i => pick {m-1} {F['group']} i.val
  leader := fun i => pick {n-1} {F['root']} i.val
  pred := fun rev i => pick {n-1} {by('tree')} i.val
  height := fun rev i => digit {by('dist')} i.val
  treeFace := fun rev i => pick {h-1} {by('face')} i.val
  treeSide := fun rev i => pick 5 {by('side')} i.val
  sideArc := fun j a => pick {d-1} {F['edge']} (6*j.val+a.val)
  witness := fun i => pick {h-1} {F['face']} i.val
  along := fun i => pick 5 {F['side']} i.val
  action := {{
    slot := fun j => digit {F['slot']} j.val
    new := fun rev j => digit {by('choice')} j.val
    a := fun i => pick {m-1} {F['first']} i.val
    b := fun i => pick {m-1} {F['last']} i.val
    path := fun i => pick {d-1} {F['path']} i.val }}
  seed := fun i => pick {m-1} {F['seeds']} i.val
  which := fun j => pick {k-1} {F['which']} j.val
  via := fun j => pick {d-1} {F['via']} j.val

theorem valid{p} : {name}.Checked {'true (13,-2)' if p==35 else 'false 0'} := by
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
  · constructor
    · unfold Moves.PathOK
      decide +kernel
    · unfold Moves.ChangesOK
      decide +kernel
    · unfold Moves.Separated
      decide +kernel
    · unfold Moves.Weak
      decide +kernel
  · unfold Tile.Forward
    decide +kernel
  · unfold Tile.wall
    decide +kernel
  · unfold Tile.matched
    decide +kernel
""" + (f"""
theorem more : Module35 {name}.patch {name}.lock (13,-2) := by
  apply Tile.insert35 _ valid35
  · decide
  · unfold Tile.inlet
    decide +kernel
  · unfold Tile.matched
    decide +kernel
  · unfold Tile.clear
    decide +kernel
""" if p==35 else f"""
theorem start{p} : Ready {name}.patch {h} {k} 0 := Tile.base _ valid{p}
""")

    if p!=2:return body
    body=body[:body.index('  action :=')].replace('Tile 13 24 8 12 2','QuotientData 13 24 8 12')
    return body+"""
theorem proof13 : t2.Good := by
  constructor
  · unfold Mesh.Verified
    decide +kernel
  · unfold QuotientData.Paths
    decide +kernel
  · unfold QuotientData.Project
    decide +kernel
  · unfold QuotientData.Exact
    decide +kernel

theorem disk13 : Disk t2.inside 13 := by
  apply Layout.shell _ (by decide)
  unfold Layout.Correct
  decide +kernel

theorem end13 : lineEnd t2.inside 0 := by
  have ex : t2.cell (t2.atTag 0)=0 := by decide +kernel
  have hi : ∀ i, (t2.cell i).1 ≤ 0 ∧ ((t2.cell i).1=0 → (t2.cell i).2 ≤ 0) := by
    decide +kernel
  refine ⟨⟨_,ex⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hi i

theorem seam13 : t2.patch.M 0 0 := by
  exact ⟨t2.index (B 0),by decide +kernel⟩
"""

def build(tiles=(3,4,5,6,35)):
    return HEADER+''.join(map(instance,tiles))+'\nend Hex.Honey.Cases\n'

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    source=ROOT/'formal'/'Cases.lean'
    generated=build().encode()
    if args.write:source.write_bytes(generated)
    else:assert source.read_bytes()==generated
    source=ROOT/'formal'/'Thirteen.lean'
    extra=build([2]).replace('Hex.Honey.Cases','Hex.Honey.Cases13').encode()
    if args.write:source.write_bytes(extra)
    else:assert source.read_bytes()==extra
    print('PASS | 5 initial tiles, 1 additional tile |',len(generated)+len(extra),'bytes')
