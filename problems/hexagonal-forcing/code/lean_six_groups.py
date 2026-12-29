"""Oriented and unordered contact families at order six."""
import argparse
from lean_six_frames import all_frames,gauge,base6,centers_list,header,end_file,seat,arr,inclusion,save


def group(tag,frames,dead):
    j=frames[0][1]
    name='Order6'+tag
    A=base6(j)
    files=['Store6x'+str(f[0]) for f in frames]
    out=header('OrderedMarks',*(['Picks'+tag] if j>=0 else []),*files)
    out += [f'def six{tag} : Stock := '+' ++ '.join(n+'.family' for n in files),'']
    if j==-1:
        L,R=('addP8','add2') if tag=='H' else ('add4','add6')
        out+=[f'theorem six{tag}_joins (p : Seat) (h : p=postB ∨ p=postC) :',
              f'    JoinsAt six{tag} hubCells postA p {L} {R} := by','  rcases h with rfl|rfl']
    else:
        pairs=[(s,t) for _,_,_,s,t,*_ in frames]+[(s,t) for s,t,_ in dead]
        out+=['open Charge C'+A+' Mid3'+tag+' Picks'+tag,'',
              f'def ordered{tag} : List (Seat × Seat) := '+arr('('+seat(s)+','+seat(t)+')' for s,t in pairs),'',
              f'theorem direct{tag} : DirectedScreen {A} tags posts pick ordered{tag} poses := by',
              '  unfold DirectedScreen DirectedPair FreePair','  decide +kernel','',
              f'theorem six{tag}_joins : ∀ p ∈ ordered{tag}, JoinsAt six{tag} {A} p.1 p.2 add2 add6 := by',
              '  intro p h',f'  simp only [ordered{tag},List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join(['rfl']*len(pairs))]
    for i,n in enumerate(files):
        out+=[f'  · exact {n}.cover.mono fun _ m => '+inclusion(i,len(files))]
    for s,t,i in dead:
        out+=[f'  · exact JoinsAt.emptyRight Picks{tag}.denied{i}']
    end_file(name,out+[''])


def sizes(sets):
    out=header(*['Order6'+a for a in sets],*['Stamp6x'+str(i) for i in range(35)],
               'SoloKeys','BarKeys5','BarKeys7','KeySplit','KeyPartition')
    groups={}
    def concat(xs):
        s=xs[0]
        for x in xs[1:]:
            s=f'({s}.add {x})'
        return s
    for a,F in sets.items():
        tags=['Stamp6x'+str(f[0]) for f in F]
        n=sum(len(f[-1]) for f in F)
        out.extend([f'def keys6{a} := '+' ++ '.join(v+'.keys' for v in tags),'',
                    f'theorem six{a}_valid : IdentifiesList six{a} keys6{a} 6 :=',
                    '  '+concat([v+'.test' for v in tags]),''])
        groups[a]=('six'+a,'keys6'+a,'six'+a+'_valid',n)
    groups.update({'T':('Store6x34.family','Stamp6x34.keys','Stamp6x34.test',521),
                   'S':('SoloStock.family','SoloKeys.keys','SoloKeys.test',128),
                   'X':('Bar5.family','BarKeys5.keys','BarKeys5.test',225),
                   'Y':('Bar7.family','BarKeys7.keys','BarKeys7.test',823)})
    labels=list('SXYHJTABCDE')
    kind=dict(zip(labels,['solo','five','seven','hub2','hub4','twin','a','b','c','d','e']))
    picks=','.join('.'+kind[a] for a in labels)
    out+=['inductive SixLabel where','  | '+' | '.join(kind.values()),'  deriving DecidableEq','',
          'def SixLabel.stock : SixLabel → Stock']
    for a in labels:
        out+=[f'  | .{kind[a]} => '+groups[a][0]]
    for a,U in [('Middle','ABCDE'),('Short',['T','Middle']),('Hub','HJ'),('Three',['Hub','Short']),
                ('Two','XY'),('Multi',['Two','Three']),('All',['S','Multi'])]:
        out+=['',f'def six{a} := '+' ++ '.join(groups[u][0] for u in U),
              f'def keys6{a} := '+' ++ '.join(groups[u][1] for u in U),
              f'theorem six{a}_valid : IdentifiesList six{a} keys6{a} 6 :=',
              '  '+concat([groups[u][2] for u in U])]
        groups[a]=('six'+a,'keys6'+a,'six'+a+'_valid',sum(groups[u][3] for u in U))
    out+=['',f'theorem six_labels : KeyPartition SixLabel.stock [{picks}] keys6All := by']
    for a in labels:
        out+=[f'  have v{a} := KeyPartition.one SixLabel.stock .{kind[a]} '+groups[a][2]]
    out+=['  exact vS.add ((vX.add vY).add ((vH.add vJ).add (vT.add ((((vA.add vB).add vC).add vD).add vE))))','',
          'theorem six_counts :','    '+' ∧\n    '.join(f'{g[1]}.length={g[3]}' for g in groups.values())+
          ' := by decide +kernel','',
          'theorem six_sizes :','    '+' ∧\n    '.join(f'{g[0]}.length={g[3]}' for g in groups.values())+
          ' := by','  rw ['+',\n    '.join(g[2]+'.size' for g in groups.values())+']','  exact six_counts','',
          'theorem six_length : keys6All.length=4309 := by decide +kernel','',
          """-- One initial filter selects bits 23, 24 and 25 of the residue.
-- Check the eight resulting lists by independent kernel evaluations.
private def bucket6 (x : ℤ) : Fin 8 :=
  ⟨(x.toNat % 2147483647 / 8388608) % 8, Nat.mod_lt _ (by decide)⟩

private theorem by_bucket6 (L : List ℤ)
    (b : ∀ i, (L.filter fun x => bucket6 x == i).Nodup) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x L ih =>
    have t := b (bucket6 x)
    rw [List.filter_cons_of_pos (by simp),List.nodup_cons] at t
    refine List.nodup_cons.mpr ⟨fun m => t.1 (List.mem_filter.mpr ⟨m,by simp⟩),ih ?_⟩
    intro i
    have a := b i
    rw [List.filter_cons] at a
    split at a
    · exact (List.nodup_cons.mp a).2
    exact a""",'']
    for i in range(8):
        out+=[f"""private theorem key_slice{i} :
    (keys6All.filter fun x => bucket6 x == {i}).Nodup := by
  apply sparse_keys 23
  decide +kernel""",'']
    out+=["""theorem six_different : keys6All.Nodup := by
  apply by_bucket6
  intro i
  have p : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by
    revert i
    decide
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact key_slice0
  · exact key_slice1
  · exact key_slice2
  · exact key_slice3
  · exact key_slice4
  · exact key_slice5
  · exact key_slice6
  · exact key_slice7""",'']
    end_file('SixKeys',out)
    print('Groups',[(a,v[3]) for a,v in groups.items()])


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    dead=[(s,t,b) for j,c,s,t,i,b,X,Y,n in centers_list() if j==0 and n==2 and i in (0,4) and b==11]
    assert len(dead)==2
    sets={}
    for j in range(5):
        sets[gauge(j)]=[f for f in all_frames() if f[1]==j]
    for tag,i in [('H',30),('J',32)]:
        sets[tag]=all_frames()[i:i+2]
    for tag,F in sets.items():
        group(tag,F,dead if tag=='A' else [])
    sizes(sets)
    save(args,'lean_six_groups.py')


if __name__=='__main__':
    run()
