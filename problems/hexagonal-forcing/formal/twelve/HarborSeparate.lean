import HarborWeight
import DuoImage

/-! Both congruence and equality up to weighted incidence-tree isomorphism preserve the five-cell count. -/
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

theorem counter_motion (a : Good A) (b : Good B) (h : Congruent A B) :
    counter A=counter B := by
  obtain ⟨D,rfl,k,hk,u⟩ := a.world
  obtain ⟨E,rfl,l,hl,v⟩ := b.world
  obtain ⟨c,F,j⟩ := h
  rw [counter_world hk u,counter_world hl v]
  choose f w using place_area (D:=D) (E:=E) (F:=F) j
  apply sum_bij (fun i _ => f i)
  · exact fun _ _ => mem_univ _
  · intro i _ t _ e
    have h : i.val.image F.f=t.val.image F.f := by rw [← w,e,w]
    exact Subtype.ext (by have z := congrArg (Finset.image F.inverse.f) h; rwa [F.unimage,F.unimage] at z)
  · intro i _
    obtain ⟨t,r⟩ := place_area (place_inverse j) i
    refine ⟨t,mem_univ _,Subtype.ext ?_⟩
    rw [w,r,F.recover]
  intro i _
  rw [w,card_image_of_injective _ F.inj]

theorem counter_tree (a : Good D.A) (b : Good E.A) (h : Books.CommonTree D E) :
    counter D.A=counter E.A := by
  obtain ⟨k,hk,u⟩ := a
  obtain ⟨l,hl,v⟩ := b
  obtain ⟨w,P,Q,_⟩ := h
  rw [numbered hk u P,numbered hl v Q]

def Collision (A B : Finset Pt) (k : ℕ) :=
  Optimal A k ∧ Optimal B k ∧ (∀ m, (read A m).card=(read B m).card) ∧
  counter A≠counter B ∧ ¬Congruent A B ∧
  ∀ D E : World, D.A=A → E.A=B → ¬Books.CommonTree D E

theorem distinct (hk : 3≤k) (a : Optimal A k) (b : Optimal B k)
    (v : ∀ m, (read A m).card=(read B m).card) (h : counter A≠counter B) :
    Collision A B k := by
  have d : Good A := ⟨k,hk,a⟩
  have e : Good B := ⟨k,hk,b⟩
  refine ⟨a,b,v,h,fun r => h (counter_motion d e r),?_⟩
  rintro D E rfl rfl
  exact fun r => h (counter_tree d e r)

end Harbors

end Hex.Honey
