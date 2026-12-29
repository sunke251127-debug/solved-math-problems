import RoomSieve
import NonaMap

/-! Use the lattice second moment only to distinguish the seven possible terminal shapes. The moment also records their arity. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World

def Bears (A : Finset Pt) (m : ℤ) :=
  ∃ D : World, D.A=A ∧ ∃ t : D.Gate, inertia (D.room t.val)=m

def Traced (m : ℤ) (A : Finset Pt) := Optimal A 9 ∧ Bears A m

variable {D E : World} {t : D.Gate} {m w : ℤ}

theorem transfer {c : Bool} {F : Chart c} (h : E.A=D.A.image F.f) (t : D.Gate) :
    inertia (D.room t.val)=inertia (E.room (placedGate h t).val) :=
  Congruent.invariant ⟨c,F,place_room h t.val⟩

theorem holds {A : Finset Pt} (e : D.A=A) (h : Bears A m) :
    ∃ t : D.Gate, inertia (D.room t.val)=m := by
  obtain ⟨E,r,z,u⟩ := h
  obtain ⟨c,F,q⟩ := (show Congruent E.A D.A by rw [r,e];exact Congruent.refl _)
  exact ⟨placedGate q z,(transfer q z).symm.trans u⟩

theorem transport {A B : Finset Pt} (e : Congruent A B) (a : Optimal A k)
    (h : Bears A m) : Bears B m := by
  obtain ⟨D,rfl,z,u⟩ := h
  have q := e.convey a
  obtain ⟨M,p⟩ := q.2.1
  let E : World := ⟨B,M,flat_iff_holeFree.mpr q.1,p⟩
  obtain ⟨c,F,d⟩ := e
  have y : E.A=D.A.image F.f := d
  exact ⟨E,rfl,placedGate y z,(transfer y z).symm.trans u⟩

theorem number (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    let m := inertia (D.room t.val)
    (m=2 ∧ D.numRegion t=1) ∨
    (m ∈ ([34,16,26] : List ℤ) ∧ D.numRegion t=2) ∨
    (m ∈ ([168,94,136] : List ℤ) ∧ D.numRegion t=3) := by
  have table : ∀ L ∈ Rooms.forms, (mark2 L=2 ∧ L.toFinset.card=2) ∨
      (mark2 L ∈ ([34,16,26] : List ℤ) ∧ L.toFinset.card=4) ∨
      (mark2 L ∈ ([168,94,136] : List ℤ) ∧ L.toFinset.card=6) := by decide +kernel
  obtain ⟨L,b,y⟩ := D.room_choices hk a t
  have u := table L b
  have c : L.toFinset.card=(D.room t.val).card := by
    obtain ⟨_,F,x⟩ := y
    rw [x,card_image_of_injective _ F.inj]
  have z : mark2 L=inertia (D.room t.val) := y.invariant
  rw [z,c,(D.six_cells hk a.2.2.1 a.2.2.2 t).2.1] at u
  dsimp only
  rcases u with ⟨v,d⟩|⟨v,d⟩|⟨v,d⟩
  · exact .inl ⟨v,by omega⟩
  · exact .inr (.inl ⟨v,by omega⟩)
  exact .inr (.inr ⟨v,by omega⟩)

end Grow.Rooms

end Hex.Honey
