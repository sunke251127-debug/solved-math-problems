import RoomRosters

/-! Proper even subsets of a listed terminal cannot themselves be balanced one-sided terminal blocks, even in the isolated patch. This removes minimisation from the recognition test. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

def LeanSide (X Y : Finset Pt) := Balanced Y ∧
    (Shut X (verts Y) true ∨ Shut X (verts Y) false)

instance leanSideDec (X Y : Finset Pt) : Decidable (LeanSide X Y) := by
  unfold LeanSide Balanced Shut
  infer_instance

def Indecomposable (X : Finset Pt) := ∀ Y ∈ X.powerset,
  (Y.card=2 ∨ Y.card=4 ∨ Y.card=6) → Y.card<X.card → ¬LeanSide X Y

instance indecDec (X : Finset Pt) : Decidable (Indecomposable X) := by
  unfold Indecomposable
  infer_instance

def eligible (L : List Pt) := Meets L.toFinset ∧
  (L.toFinset.card=2 ∨ L.toFinset.card=4 ∨ L.toFinset.card=6) ∧
  Balanced L.toFinset ∧ Indecomposable L.toFinset

theorem inside_primitive {X : Finset Pt} (p : TrialRoom A X)
    (h : Indecomposable X) : LocalEnd A X := by
  refine ⟨p,?_⟩
  intro Y r g
  by_contra n
  have e : Y.card<X.card := card_lt_card (ssubset_of_subset_of_ne r n)
  apply h Y (mem_powerset.mpr r) g.sizes e
  obtain ⟨c,t⟩ := g.test
  have y : Shut X (verts Y) c := fun q v => t.shut q (edges_mono p.sub v)
  exact ⟨t.balance,by cases c;exact Or.inr y;exact Or.inl y⟩

end Grow.Rooms

end Hex.Honey
