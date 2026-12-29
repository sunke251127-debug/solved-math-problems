import RoomCert
import TripodCount

/-! The single clipped area at orders two through four accounts for every terminal. It forces each one to be the same two-cell shape. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

theorem initial_end (a : Optimal D.A k) (l : 2≤k) (u : k≤4) (t : D.Gate) :
    Congruent basePair.toFinset (D.room t.val) := by
  obtain ⟨i,c,_,_,_,e⟩ := D.first_clip l u a.2.2.1 a.2.2.2
  have p {x} (m : x ∈ D.room t.val) : t ∈ (D.sector i).near ∧ x ∈ (D.sector i).sight t := by
    have v : x ∈ D.clip i := e.symm ▸ D.room_sub _ m
    obtain ⟨s,z,y⟩ := (D.sector i).in_visible.mp
      ((mem_union.mp v).resolve_left (fun r => disjoint_left.mp (D.diff i t) r m))
    have g : t=s := D.terminals.unique_cell m (mem_filter.mp y).1
    rw [g]
    exact ⟨z,y⟩
  obtain ⟨x,b⟩ := D.end_non (D.gate t)
  obtain ⟨F,g⟩ := D.dock_exists c (p b).1
  refine ⟨_,F,?_⟩
  have q : D.room t.val=(D.sector i).sight t :=
    Subset.antisymm (fun _ y => (p y).2) (filter_subset _ _)
  rw [q,← g.two_cells c]
  simp [basePair]

theorem small_mark (a : Optimal D.A k) (l : 2≤k) (u : k≤4) (t : D.Gate) :
    inertia (D.room t.val)=2 :=
  (initial_end a l u t).invariant.symm.trans (by decide +kernel)

theorem second_two : RealAt 2 2 := by
  obtain ⟨A,a,e,f,g⟩ := (graph_minimum (by decide : 1≤2)).1
  have p : Optimal A 2 := ⟨e,f,g,a⟩
  obtain ⟨M,w⟩ := f
  let D : World := ⟨A,M,flat_iff_holeFree.mpr e,w⟩
  have y := D.gates_lower (k:=2) (by decide) (g ▸ D.firm (witness_iff D.A))
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card D.Gate)
  exact ⟨A,p,D,rfl,t,small_mark (D:=D) p (by decide) (by decide) t⟩

theorem earliest_four (r : RealAt k m) (l : 2≤k) (b : m≠2) : 5≤k := by
  by_contra! v
  obtain ⟨_,a,D,rfl,t,e⟩ := r
  exact b (e.symm.trans (small_mark (D:=D) a l (by omega) t))

end Grow.Rooms

end Hex.Honey
