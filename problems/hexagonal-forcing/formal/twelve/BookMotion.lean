import BookBit

/-! Both parts of the key commute with lattice congruence, even if the target graph has been given a different perfect matching. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

open World
open scoped Classical
variable {D E : World} {c : Bool} {F : Chart c}
variable (e : E.A=D.A.image F.f)
include e

theorem leaf_motion (v : HasLeaf D) : HasLeaf E := by
  obtain ⟨i,j,z,s,t,d⟩ := v
  obtain ⟨h,x⟩ := place_area e i
  obtain ⟨l,y⟩ := place_area e j
  exact ⟨h,l,place_adj_area e x y z,
    by rw [x,card_image_of_injective _ F.inj,s],
    by rw [y,card_image_of_injective _ F.inj,t],(place_degrees e y).2.trans d⟩

theorem profiles_motion : profiles D=profiles E := by
  choose f p using place_area e
  have m : Function.Injective f :=
    fun i j h => by_contra (fun n => image_area_ne (p i) (p j) n h)
  refine map_sizes univ univ f _ _ (fun _ _ => mem_univ _) m ?_ ?_
  · intro j _
    obtain ⟨i,w⟩ := place_area (place_inverse e) j
    have r : i.val=(f i).val.image F.inverse.f := by rw [p,F.unimage]
    exact ⟨i,mem_univ _,by_contra (fun n => image_area_ne r w n rfl)⟩
  intro i _
  rw [dataAt,dataAt,(place_degrees e (p i)).2,p,card_image_of_injective _ F.inj]

omit e in
theorem intrinsic_congr (z : Congruent D.A E.A) : intrinsic D=intrinsic E := by
  obtain ⟨c,F,h⟩ := z
  have k : HasLeaf D ↔ HasLeaf E :=
    ⟨leaf_motion h,leaf_motion (place_inverse h)⟩
  rw [intrinsic,intrinsic,profiles_motion h]
  simp only [k]

end Hex.Honey.Books
