import RoomScan

/-! An embedded irreducible patch supplies a terminal certificate without naming any edges of a matching. Used for the sharpness examples. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

def Cert (A X : Finset Pt) :=
  X ⊆ A ∧ X.Nonempty ∧ Saturated A X ∧ LeanSide A X ∧ Indecomposable X

instance certDec (A X : Finset Pt) : Decidable (Cert A X) := by
  unfold Cert Saturated
  infer_instance

theorem gate_from_cert {X : Finset Pt} (c : Cert D.A X)
    (sizes : ∀ t : D.Gate, (D.room t.val).card=2 ∨ (D.room t.val).card=4 ∨
      (D.room t.val).card=6) : ∃ t : D.Gate, D.room t.val=X := by
  obtain ⟨s,⟨x,b⟩,z,⟨e,l⟩,d⟩ := c
  have y : ∃ j, Tight D.A (verts X) j := by
    have g : (verts X).Nonempty := ⟨_,has_vertex b 0⟩
    rcases l with r|r
    · exact ⟨true,verts_mono s,g,e,r⟩
    exact ⟨false,verts_mono s,g,e,r⟩
  obtain ⟨_,u⟩ := y
  obtain ⟨t,q⟩ := D.has_end u
  have v : D.room t.val ⊆ X := fun x m =>
    z x (D.room_sub _ m) ((D.inRoom.mp m).2.trans q)
  have r : D.room t.val=X := by
    by_contra n
    apply d _ (mem_powerset.mpr v) (sizes t) (card_lt_card (ssubset_of_subset_of_ne v n))
    have p : ∃ j, Tight D.A (verts (D.room t.val)) j := by
      rw [D.end_verts (D.gate t)]
      exact D.tight_gate t
    obtain ⟨j,w⟩ := p
    have o : Shut X (verts (D.room t.val)) j := fun _ b => w.shut _ (edges_mono s b)
    exact ⟨w.balance,by cases j;exact Or.inr o; exact Or.inl o⟩
  exact ⟨t,r⟩

theorem of_cert {X : Finset Pt} (a : Optimal A k) (h : 3≤k) (c : Cert A X)
    (p : inertia X=m) : Bears A m := by
  obtain ⟨M,f⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,f⟩
  obtain ⟨t,r⟩ := gate_from_cert (D:=D) c (fun y => (D.try_gate h a y).sizes)
  exact ⟨D,rfl,t,(congrArg inertia r).trans p⟩

def RealAt (k : ℕ) (m : ℤ) := ∃ A, Optimal A k ∧ Bears A m

end Grow.Rooms

end Hex.Honey
