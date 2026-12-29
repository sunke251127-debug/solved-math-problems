import HallGate
import ChartMIS

/-! A matching-free test on at most six connected cells and their neighbours. Saturation asks for every cell fully covered by the tested vertices. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {b : D.Block} {t u : D.Gate} {k : ℕ}
variable {U : Finset V} {e : Seg} {c : Bool} {v z : V} {X Y A : Finset Pt}

def Saturated (A X : Finset Pt) := ∀ p ∈ A, corners p ⊆ verts X → p ∈ X

structure TrialRoom (A X : Finset Pt) : Prop where
  sub : X ⊆ A
  linked : Meets X
  sizes : X.card=2 ∨ X.card=4 ∨ X.card=6
  full : Saturated A X
  test : ∃ c, Tight A (verts X) c

def LocalEnd (A X : Finset Pt) :=
  TrialRoom A X ∧ ∀ Y ⊆ X, TrialRoom A Y → Y=X

theorem try_gate (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    TrialRoom D.A (D.room t.val) := by
  have b := D.gate t
  have f := D.end_flat b
  have p := card_pos.mpr f.non
  obtain ⟨u,h,_,_⟩ := D.six_cells hk a.2.2.1 a.2.2.2 t
  refine ⟨D.room_sub _,f.linked,by omega,?_,?_⟩
  · intro x s r
    exact D.inRoom.mpr ⟨s,r.trans (D.room_verts _)⟩
  rw [D.end_verts b]
  exact D.tight_gate t

theorem TrialRoom.contains (a : TrialRoom D.A X) : ∃ t : D.Gate, D.room t.val ⊆ X := by
  obtain ⟨_,u⟩ := a.test
  obtain ⟨t,q⟩ := D.has_end u
  refine ⟨t,fun x m => a.full x (D.room_sub _ m) ((D.inRoom.mp m).2.trans q)⟩

theorem gate_of_room_sub (e : D.room t.val ⊆ D.room u.val) : t=u := by
  apply Subtype.ext
  apply D.block_rigid
  rw [← D.end_verts (D.gate t)]
  exact (verts_mono e).trans (D.room_verts _)

theorem local_end_iff (hk : 3≤k) (a : Optimal D.A k) :
    LocalEnd D.A X ↔ ∃ t : D.Gate, D.room t.val=X := by
  constructor
  · rintro ⟨w,f⟩
    obtain ⟨t,z⟩ := w.contains D
    exact ⟨t,f _ z (D.try_gate hk a t)⟩
  rintro ⟨t,rfl⟩
  refine ⟨D.try_gate hk a t,fun Y e b => ?_⟩
  obtain ⟨u,z⟩ := b.contains D
  exact Subset.antisymm e ((D.gate_of_room_sub (z.trans e)) ▸ z)

end Hex.Honey.World
