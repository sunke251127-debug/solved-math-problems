import HarborWeight
import EstuaryFilter

/-! Read the number of private neighbours of a region using two-cell windows. It equals its total port number minus the shared degree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Books

def brushes (C U : Finset Pt) := U.card=2 ∧ ∃ p ∈ C, p ∈ halo U

instance (C U) : Decidable (brushes C U) := by
  unfold brushes
  infer_instance

def pend (W : Finset (Finset Pt)) (C : Finset Pt) : ℕ :=
  (W.filter (brushes C)).card

theorem brush_iff (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) (t : D.Gate) :
    brushes i.val (D.room t.val) ↔ t ∈ D.split.neighbors i \ D.joint i := by
  have z := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1
  letI : Nonempty D.Area := ⟨i⟩
  have y := D.area_pos t
  rw [mem_sdiff,D.at_joint]
  constructor
  · rintro ⟨e,p,m,f⟩
    obtain ⟨⟨x,q,d⟩,_⟩ := in_halo.mp f
    exact ⟨(D.split.at_i i t).mpr ((D.split.adj i t).mpr ⟨p,m,x,q,d.symm⟩),by omega⟩
  rintro ⟨m,r⟩
  have u : ¬2≤D.numRegion t := fun z => r ⟨m,z⟩
  obtain ⟨p,b,x,d,j⟩ := (D.split.adj i t).mp ((D.split.at_i i t).mp m)
  refine ⟨by omega,p,b,in_halo.mpr ⟨⟨x,d,j.symm⟩,?_⟩⟩
  obtain ⟨R,S,c⟩ := D.tree_cut (D.at_area.mpr m)
  exact fun u => disjoint_left.mp (D.shore_off c) b (D.shore_ends c u)

theorem pend_eq (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    pend (windows D.A) i.val=ports i.val.card-(D.joint i).card := by
  have z : (windows D.A).filter (brushes i.val)=
      (D.split.neighbors i \ D.joint i).image (fun t : D.Gate => D.room t.val) := by
    ext X
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨m,f⟩
      obtain ⟨t,rfl⟩ := Good.room ⟨k,hk,a⟩ m
      exact ⟨t,(brush_iff hk a i t).mp f,rfl⟩
    rintro ⟨t,b,rfl⟩
    exact ⟨win.mpr (pattern_here (by omega) a t),(brush_iff hk a i t).mpr b⟩
  have inj : Function.Injective (fun t : D.Gate => D.room t.val) := by
    intro t u m
    change D.room t.val=D.room u.val at m
    obtain ⟨x,h⟩ := D.terminals.non t
    exact D.terminals.unique_cell h
      (show x ∈ D.room u.val from m ▸ (show x ∈ D.room t.val from h))
  rw [pend,z,card_image_of_injective _ inj,card_sdiff_of_subset (show D.joint i ⊆
    D.split.neighbors i from filter_subset ..),(labels D hk a i).2.1]
  rfl

end Harbors

end Hex.Honey
