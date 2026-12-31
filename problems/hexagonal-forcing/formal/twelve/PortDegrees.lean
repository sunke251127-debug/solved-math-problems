import DuoImage
import AreaFlow

/-! Area incidence invariants under any lattice congruence and independent matchings. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D E : World} {i r l : D.Area} {j h v : E.Area} {t : D.Gate}
variable {c : Bool} {F : Chart c} {k n : ℕ}
variable (e : E.A=D.A.image F.f)
include e

theorem placed_gate_inj : Function.Injective (placedGate e) :=
  fun _ _ p => Subtype.ext ((placement e).injective (congrArg Subtype.val p))

omit e in
theorem image_area_ne (x : j.val=i.val.image F.f) (y : h.val=r.val.image F.f)
    (a : i≠r) : j≠h := by
  rintro rfl
  have w := congrArg (Finset.image F.inverse.f) (x.symm.trans y)
  rw [F.unimage,F.unimage] at w
  exact a (Subtype.ext w)

theorem place_joint (x : j.val=i.val.image F.f) (a : t ∈ D.joint i) :
    placedGate e t ∈ E.joint j := by
  obtain ⟨r,n,u⟩ := D.pair_regions a
  obtain ⟨h,y⟩ := place_area e r
  have f := place_port e x (D.at_joint.mp a).1
  have g := place_port e y (D.at_joint.mp u).1
  refine E.at_joint.mpr ⟨f,?_⟩
  rw [← E.area_card,← card_pair (image_area_ne x y n.symm)]
  exact card_le_card (insert_subset (E.at_area.mpr f) (singleton_subset_iff.mpr (E.at_area.mpr g)))

theorem place_degrees_le (x : j.val=i.val.image F.f) :
    (D.figures i).q ≤ (E.figures j).q ∧ (D.joint i).card ≤ (E.joint j).card := by
  exact ⟨card_le_card_of_injOn (placedGate e) (fun _ m => place_port e x m)
      (placed_gate_inj e).injOn,
    card_le_card_of_injOn (placedGate e) (fun _ m => place_joint e x m)
      (placed_gate_inj e).injOn⟩

theorem place_degrees (x : j.val=i.val.image F.f) :
    (E.figures j).q=(D.figures i).q ∧ (E.joint j).card=(D.joint i).card := by
  have p := place_degrees_le e x
  have y : i.val=j.val.image F.inverse.f := by rw [x,F.unimage]
  have q := place_degrees_le (place_inverse e) y
  exact ⟨le_antisymm q.1 p.1,le_antisymm q.2 p.2⟩

end Hex.Honey.World
