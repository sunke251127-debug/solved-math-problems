import TideSigns

/-! Recover every signed incidence directly from the coordinates. No matching, colouring, decomposition or order is an input to the recovered value. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {i : D.Area} {t : D.Gate}

noncomputable def signedAt (A X : Finset Pt) (p : Pt) : ℤ :=
  if stamp (basin A X p).card%2=1 then 0
  else if X.card=6 ∧ quiet A X ∧ (_root_.Hex.Honey.component (ground A) p).card=5 then -1 else 1

theorem Inc.weight (hk : 3≤k) (a : Optimal D.A k) (b : Inc D i t p U) :
    signedAt D.A (D.room t.val) p=D.valence i t := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,u,v,_⟩ := D.edge_weight hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 b.member
  rw [signedAt,b.basin_eq hk a,pin_region (by omega) a b.1]
  have z := b.odd hk a
  have y := loss_location hk a b.member
  simp only [z,← y]
  split_ifs <;> omega

def LinkAt (A Y X : Finset Pt) (w : ℤ) : Prop :=
  Y ∈ components (ground A) ∧
    ∃ p ∈ Y, Contact A X p ∧ signedAt A X p=w

theorem signed_iff (hk : 3≤k) (a : Optimal D.A k) {w : ℤ} :
    LinkAt D.A Y X w ↔ ∃ (i : D.Area) (t : D.Gate),
      i.val=Y ∧ D.room t.val=X ∧ i ∈ D.adjacentAreas t ∧ D.valence i t=w := by
  constructor
  · rintro ⟨g,p,b,h,rfl⟩
    obtain ⟨i,t,rfl,v⟩ := h.recover hk a
    rw [ground_eq (by omega) a] at g
    let j : D.Area := ⟨Y,g⟩
    have e : i=j := D.split.C.unique_cell v.1 (show p ∈ j.val from b)
    exact ⟨i,t,congrArg Subtype.val e,rfl,v.member,(v.weight hk a).symm⟩
  rintro ⟨i,t,rfl,rfl,m,rfl⟩
  obtain ⟨p,_,b⟩ := pin_from hk a m
  exact ⟨by rw [ground_eq (by omega) a];exact i.property,p,b.1,b.contact hk a,b.weight hk a⟩

theorem fee_side (hk : 3≤k) (a : Optimal D.A k) (b : Inc D i t p U)
    {R : Finset D.Gate} {S : Finset D.Area}
    (e : D.IsCut i t R S) (x : D.sectionCells R S=U) :
    (stamp U.card:ℤ)+signedAt D.A (D.room t.val) p=1+2*((∑ j ∈ S,D.fee j : ℕ):ℤ) := by
  rw [b.weight hk a,← x,(D.stamp_identity hk a b.member e).1,debit]
  omega

end Shores

end Hex.Honey
