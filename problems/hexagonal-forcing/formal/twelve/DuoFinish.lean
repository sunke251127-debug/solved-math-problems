import DuoSignal
import DuoPlace

/-! Joining a 20-cell side and a 55-cell side on a nine-cell core.
Their charges add to nine in either state of the common terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {A S T X Y Z : Finset Pt}

theorem SupportedPivot.negative (a : SupportedPivot A Z true 1)
    (x : PricedArm S X true 3 2) (y : PricedArm T Y true 6 7)
    (r : MarkedExtension T Y false)
    (s : S ⊆ Z) (t : T ⊆ Z)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y)
    (c : A.card+X.card+Y.card=H 10) (d : Z.card=6) :
    NegativeTen (A ∪ X ∪ Y) := by
  have g : (A ∪ X ∪ Y).card=H 10 := by
    have ax := disjoint_patch x.clear u
    have ay := disjoint_patch y.clear v
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ay,w.disj⟩),
      card_union_of_disjoint ax,c]
  obtain ⟨f,⟨P,M⟩,e,h,z⟩ := a.charge_pair (n:=6) x y s t u v w (by decide)
    (fun Q => BranchMark Q T false)
    (fun P _ e i m => i.extend_mark e m (r P e i.lp) rfl)
  change P=areaOf (A ∪ X ∪ Y) at e
  subst P
  let D : World := ⟨_,M,f,h.perfect⟩
  have j : Optimal D.A 10 := needed_optimum (by decide : 1≤10) g f rfl h.perfect h.need
  have q : Z ⊆ D.A := (a.sub.trans subset_union_left).trans subset_union_left
  obtain ⟨p,b,o⟩ := World.pivot_triple (D:=D) j (by decide) q d h
  exact ⟨j,D,rfl,World.marked_negative j b (o.symm ▸ t) z⟩

end Hex.Honey
