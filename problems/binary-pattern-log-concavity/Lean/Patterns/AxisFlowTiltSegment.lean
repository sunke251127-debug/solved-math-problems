import Patterns.AxisFlowTilt

/-!
# A comparison along a monotone part of a binomial row

Each step uses one of the two adjacent heights.
The resulting two bounds compose because the
height decreases as the squared distance increases.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

structure Segment (s : ℕ) (M L U A B x y : ℝ) : Prop where
  fall : B ≤ A
  farther : x ≤ y
  lower : s*(y-x)*B ≤ 2*M*U*(A-B)
  upper : 2*M*L*(A-B) ≤ s*(y-x)*A

theorem Segment.flat (s : ℕ) (M L U A x : ℝ) : Segment s M L U A A x x := by
  constructor <;> simp

theorem Segment.join (h : Segment s M L U A B x y)
    (h' : Segment s M L U B t y z) : Segment s M L U A t x z := by
  refine ⟨h'.fall.trans h.fall,h.farther.trans h'.farther,?_,?_⟩
  · have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr h.farther)
    linarith only [h.lower,h'.lower,mul_le_mul_of_nonneg_left h'.fall hn]
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr h'.farther)
  linarith only [h.upper,h'.upper,mul_le_mul_of_nonneg_left h.fall hn]

theorem segment_unit (hM : 0 < M) (hd : 0 < d) (hl : L ≤ d) (hu : d ≤ U)
    (he : 2*M*d*(A-B) = (s:ℝ)*(y-x)*t)
    (ht : 0 ≤ t) (hf : x ≤ y) (h : t=A ∨ t=B) :
    Segment s M L U A B x y := by
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr hf)
  have hb := nonneg_of_mul_nonneg_right (show 0 ≤ 2*M*d*(A-B) by
    rw [he]; exact mul_nonneg hh ht) (show 0 < 2*M*d by positivity)
  have ha := sub_nonneg.mp hb
  have hm := mul_nonneg hM.le hb
  obtain ⟨ht₁,ht₂⟩ : B ≤ t ∧ t ≤ A := by rcases h with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  refine ⟨ha,hf,?_,?_⟩
  · linarith only [he,mul_le_mul_of_nonneg_left ht₁ hh,mul_le_mul_of_nonneg_right hu hm]
  linarith only [he,mul_le_mul_of_nonneg_left ht₂ hh,mul_le_mul_of_nonneg_right hl hm]

end Patterns.Weighted.AxisFlow
