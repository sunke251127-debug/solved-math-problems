import PairFrame
import SignedTypes

/-! Translate a fixed lattice point to the origin and align a reference reflection by rotating the coordinate frame. Conjugation preserves the two possible mirror signs. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

theorem base_sign (l : 1≤k) (a : Optimal A k) (p : Detail A r true s) :
    AxisSign (!tint (baseTurn r s false)) A := by
  by_cases z : r=1 ∧ s=true
  · rw [show baseTurn r s false=0 by simp [baseTurn,z.1,z.2]]
    exact p.2.mpr z.2
  have y : r≠1 ∨ s=false := by
    by_cases t : r=1
    · right
      cases s
      · rfl
      exact (z ⟨t,rfl⟩).elim
    exact .inl t
  rw [show baseTurn r s false=1 by simp [baseTurn,z]]
  exact (detail_exchange l a p).mpr ⟨rfl,y⟩

theorem align_axis (m : AxisSign (!tint i) A) (p : Pt) :
    ∃ j, i ∈ angles (A.image (locate p j).map) true := by
  obtain ⟨h,t,x,w⟩ := m
  have a : ∀ u v : I, (!tint u)=(!tint v) → ∃ j : I, j+j+u=v := by decide +kernel
  obtain ⟨j,y⟩ := a h.turn i x
  let f := locate p j
  refine ⟨j,angle_iff.mpr ⟨f.axisImage h,rfl,y,?_⟩⟩
  rw [image_image,Pose.axis_map t,← image_image,← w]

def FitsModel (A : Finset Pt) (r : ℕ) (b s e : Bool) :=
  ∃ B, Congruent A B ∧ ∀ f : Pose, B=B.image f.map ↔ Model r b s e f

theorem block_point (l : 1≤k) (a : Optimal A k) (u : Detail A r b s)
    (z : HasPoint A) : FitsModel A r b s false := by
  obtain ⟨p,y⟩ := z
  have h : ∃ j, b=true → baseTurn r s false ∈ angles (A.image (locate p j).map) true := by
    cases b
    · exact ⟨0,by simp⟩
    obtain ⟨i,t⟩ := align_axis (base_sign l a u) p
    exact ⟨i,fun _ => t⟩
  obtain ⟨j,v⟩ := h
  have c : Congruent A (A.image (locate p j).map) := Congruent.pose_iff.mpr ⟨_,rfl⟩
  have d := y.move (locate p j)
  rw [locate_zero] at d
  exact ⟨_,c,matches_model (transfer c u.1) d v⟩

end PointGroup

end Hex.Honey
