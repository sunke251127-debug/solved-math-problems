import HarborInland

/-! A terminal with a single contact isolates exactly its own cells. Its two-cell contribution changes in a controlled way even when it becomes a shared terminal. -/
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

structure Mouth (A X : Finset Pt) (o p : Pt) : Prop where
  good : Good A
  window : X ∈ windows A
  start : o ∈ X
  halo : spots A X={p}
  two : X.card=2

theorem Mouth.step (h : Mouth A X o p) : p ∈ A ∧ o≠p ∧ o ∈ A := by
  have v : p ∈ spots A X := h.halo.symm ▸ mem_singleton_self _
  obtain ⟨m,r⟩ := mem_inter.mp v
  exact ⟨m,fun w => (in_halo.mp r).2 (w ▸ h.start),inside h.window h.start⟩

theorem Mouth.fibre (h : Mouth A X o p) : component (A.erase p) o=X := by
  have v : p ∈ spots A X := h.halo.symm ▸ mem_singleton_self _
  have s := (in_halo.mp (mem_inter.mp v).2).2
  refine flood h.start (fun x m => mem_erase.mpr ⟨fun w => s (w ▸ m),inside h.window m⟩)
    (h.good.connected h.window).2 ?_
  intro x m y j d
  by_contra n
  have t : y ∈ spots A X := mem_inter.mpr
    ⟨(mem_erase.mp j).2,in_halo.mpr ⟨⟨x,m,d⟩,n⟩⟩
  rw [h.halo,mem_singleton] at t
  exact (mem_erase.mp j).1 t

theorem Mouth.root (h : Mouth A X o p) (m : ℕ) :
    (read A m).card=hit m 2 true+entry A o (hit m) := by
  rw [h.good.single h.window h.start,score,h.halo,sum_singleton]
  have r : p ∈ spots A X := h.halo.symm ▸ mem_singleton_self _
  rw [h.good.basin h.window r h.start,h.fibre,h.two]
  rfl

structure Bridge (A B X Y : Finset Pt) (o p : Pt) (R : Finset Pt) : Prop where
  dock : Dock A B o
  good : Good (A ∪ B)
  rim : Y ∈ windows (A ∪ B)
  start : o ∈ Y
  pins : spots (A ∪ B) Y=insert p R
  matchCap : Y ∩ A=X
  right : R ⊆ B
  fresh : o ∉ R

noncomputable def far (B R : Finset Pt) (o : Pt) (m v : ℕ) :=
  ∑ q ∈ R, hit m ((component (B.erase q) o).card+
    if o ∈ component (B.erase q) o then v-1 else 0) true

theorem Bridge.mouth (b : Bridge A B X Y o p R) (h : Mouth A X o p) (m : ℕ) :
    score (A ∪ B) Y o (hit m)=hit m (2+(B.card-1)) true+far B R o m A.card := by
  obtain ⟨g,n,u⟩ := h.step
  have e : p ∉ R := fun t => n (b.dock.overlap p g (b.right t)).symm
  rw [score,b.pins,sum_insert e]
  congr 1
  · have z : p ∈ spots (A ∪ B) Y := b.pins.symm ▸ mem_insert_self _ _
    rw [b.good.basin b.rim z b.start,b.dock.left_size u n g,h.fibre,h.two,if_pos h.start]
    rfl
  apply sum_congr rfl
  intro q i
  have z : q ∈ spots (A ∪ B) Y := b.pins.symm ▸ mem_insert_of_mem i
  rw [b.good.basin b.rim z b.start,union_comm,
    b.dock.swap.left_size b.dock.right (fun f => b.fresh (f.symm ▸ i)) (b.right i)]
  rfl

end Harbors

end Hex.Honey
