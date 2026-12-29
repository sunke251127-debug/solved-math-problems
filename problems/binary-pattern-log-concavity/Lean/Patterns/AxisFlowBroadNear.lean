import Patterns.AxisFlowBroadAverage

/-!
# Combining bounds about the unit element

These estimates will also be used for the amplitude.
For a product, the mixed real error can always be
bounded by the product of the two norm errors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def BroadNear (X : ℂ) (a b : ℝ) : Prop := ‖X-1‖ ≤ a ∧ |(X-1).re| ≤ b

theorem broad_near_unit (ht : |t| ≤ a) : BroadNear (phaseUnit t) a (a^2/2) := by
  refine ⟨(phase_unit_le t).trans ht,?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  linarith only [hh,broad_unit_quad t]

theorem BroadNear.weaken (h : BroadNear X a b) (ha : a ≤ v) (hb : b ≤ w) :
    BroadNear X v w := ⟨h.1.trans ha,h.2.trans hb⟩

theorem BroadNear.norm_of_diff (hd : ‖X-1‖ ≤ a) : BroadNear X a a :=
  ⟨hd,(Complex.abs_re_le_norm _).trans hd⟩

theorem BroadNear.mul (ha : BroadNear X a b) (hb : BroadNear Y v w) (hn : ‖Y‖ ≤ 1) :
    BroadNear (X*Y) (a+v) (b+w+a*v) := by
  constructor
  · rw [show X*Y-1=(X-1)*Y+(Y-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ha.1) hb.1
  rw [show X*Y-1=(X-1)+(Y-1)+(X-1)*(Y-1) by ring,Complex.add_re,Complex.add_re]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (Complex.abs_re_le_norm _)).trans
  rw [norm_mul]
  exact add_le_add (add_le_add ha.2 hb.2) (mul_le_mul ha.1 hb.1 (norm_nonneg _)
    ((norm_nonneg _).trans ha.1))

theorem BroadNear.rotate (ha : ‖X-1‖ ≤ a) (hu : |u| ≤ d) :
    BroadNear (X*phaseUnit u) (a+d) (a+d^2/2) := by
  have hm := broad_near_unit hu
  have he : X*phaseUnit u-1=(X-1)*phaseUnit u+(phaseUnit u-1) := by ring
  have hn : ‖(X-1)*phaseUnit u‖ ≤ a := by rw [norm_mul,phase_norm_one,mul_one]; exact ha
  constructor
  · rw [he]
    exact (norm_add_le _ _).trans (add_le_add hn hm.1)
  rw [he,Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hn) hm.2)

end Patterns.Weighted.AxisFlow
