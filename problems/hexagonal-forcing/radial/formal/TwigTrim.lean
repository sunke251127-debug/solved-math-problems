import TwigReserve

/-! Independent requests concatenate. Group the ports by root and remember only the total and the nonroot histogram. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
variable {R S T : Multiset ℕ} {G : List Pose} {V : List ℕ}

variable {J C : List Bay} {F : List ℕ}

theorem Request.width (p : Request J V R) : V.length=J.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem Request.append (a : Request J V R) (b : Request C F S) :
    Request (J++C) (V++F) (R+S) := by
  induction a with
  | nil => rw [zero_add,List.nil_append,List.nil_append];exact b
  | cons q _ ih =>
    rw [List.cons_append,List.cons_append,add_assoc]
    exact Request.cons q ih

def Trim (J : List Bay) (j : ℕ) (R : Multiset ℕ) :=
  ∃ V, Request J V R ∧ V.sum+1=j

theorem Request.trim {j : ℕ} (a : Request J V R) (v : V.sum+1=j)
    (w : R=T) : Trim J j T := ⟨V,w ▸ a,v⟩

theorem Request.blank (J : List Bay) : Trim J 1 0 := by
  induction J with
  | nil => exact ⟨[],Request.nil,rfl⟩
  | cons b J ih =>
    obtain ⟨V,h,e⟩ := ih
    have p := Request.cons (Permit.nil b.port b.cells) h
    rw [add_zero] at p
    exact ⟨_,p,by rw [List.sum_cons,zero_add,e]⟩

theorem Request.push (b : Bay) (h : Request J V R) :
    Request (b::J) (0::V) R := by
  have p := Request.cons (Permit.nil b.port b.cells) h
  rwa [zero_add] at p

end Radial
end Hex.Honey
