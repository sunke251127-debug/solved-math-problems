import ReadBoth

/-! Orient the spanning list so the unique eight-terminal region
is in its first half. Every order gives the same reading of the
original frequency function. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}
variable {L M : List D.Area} {v w : D.Area}


def station (n j : ℕ) := payAll (markerWord (2*j) (2*(n-j)))

def NearPosition (r : D.Area) (n j : ℕ) :=
  ∃ L M : List D.Area, D.Traversal n (L++r::M) ∧ L.length=2*j ∧ L.length≤M.length

theorem orient_mark (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (q : D.ExtraPath n r) : ∃ j, D.NearPosition r n j := by
  obtain ⟨c,W,d,e,h,f⟩ := q.2.2.2
  have m : r ∈ W := List.mem_toFinset.mp (e.symm ▸ mem_univ r)
  obtain ⟨L,M,rfl⟩ := List.mem_iff_append.mp m
  have b : D.Traversal n (L++r::M) := ⟨d,e,h,D.route_chain f⟩
  by_cases y : L.length≤M.length
  · have w := (D.marked_value p a g q b).1
    exact ⟨L.length/2,L,M,b,by omega,y⟩
  have u : D.Traversal n (M.reverse++r::L.reverse) := by
    simpa only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
      using b.other
  have w := (D.marked_value p a g q u).1
  rw [List.length_reverse] at w
  exact ⟨M.length/2,_,_,u,by rw [List.length_reverse];omega,
    by rw [List.length_reverse,List.length_reverse];omega⟩

theorem read_station (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (q : D.ExtraPath n r) {j : ℕ} (f : D.NearPosition r n j) :
    j≤n/2 ∧ frequency D.A=station n j := by
  obtain ⟨L,M,b,e,h⟩ := f
  have y := b.size
  rw [List.length_append,List.length_cons] at y
  have c := (D.marked_value p a g q b).2
  rw [e,show M.length=2*(n-j) by omega] at c
  exact ⟨by omega,c⟩

end Hex.Honey.World

namespace Hex.Honey
open World
variable {n : ℕ} {A : Finset Pt}

theorem station_exists (p : 0<n) (a : JointOptimal A (4*n+4)) :
    ∃ j≤n/2, frequency A=station n j := by
  obtain ⟨M,m⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,m⟩
  obtain ⟨r,g,_⟩ := D.unique_gap a.1
  have q := (D.joint_extra p a.1 g).mp a
  obtain ⟨j,h⟩ := D.orient_mark p a.1 g q
  exact ⟨j,D.read_station p a.1 g q h⟩

end Hex.Honey
