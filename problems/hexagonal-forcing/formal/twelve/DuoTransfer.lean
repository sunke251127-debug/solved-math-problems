import DuoLocate

/-! Preserve the distinguished incidence even when the destination
is represented by a different perfect matching. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {D E : World} {i : D.Area} {j : E.Area} {t : D.Gate} {c : Bool} {F : Chart c}
variable {k : ℕ} (e : E.A=D.A.image F.f)
include e

theorem place_degree_le (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (r : j.val=i.val.image F.f) : (D.joint i).card ≤ (E.joint j).card := by
  refine card_le_card_of_injOn (placedGate e) ?_ ?_
  · intro t m
    obtain ⟨u,v⟩ := D.at_joint.mp m
    exact E.at_joint.mpr ⟨place_port e r u,by rwa [place_count e hk a b]⟩
  intro t _ u _ z
  exact Subtype.ext ((placement e).injective (congrArg Subtype.val z))

theorem place_degree_eq (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (r : j.val=i.val.image F.f) : (E.joint j).card=(D.joint i).card := by
  apply le_antisymm _ (place_degree_le e hk a b r)
  apply place_degree_le (place_inverse e) hk b a
  rw [r,image_image]
  simp [Function.comp_def,F.undo]

theorem place_loss (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (r : j.val=i.val.image F.f) (m : (i,t) ∈ D.losses) :
    (j,placedGate e t) ∈ E.losses := by
  obtain ⟨x,y,u,v⟩ := (D.locate_loss T hk a).mp m
  rw [E.locate_loss T hk b,place_clip_eq e r,card_image_of_injective _ F.inj,
    place_degree_eq e hk a b r,place_count e hk a b]
  exact ⟨x,y,place_port e r u,v⟩

end Hex.Honey.World
