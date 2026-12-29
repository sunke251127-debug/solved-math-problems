import Patterns.AxisFlowCubicGap

/-!
# Choosing the branch near the real gap

Before using the squared equation, keep track of the
sign by bounding the distance to one. Rotation by the
ordinary mean costs at most half a step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_turn (h : ‖X-1‖ ≤ a) (hu : |u| ≤ b) :
    ‖X*phaseUnit u-1‖ ≤ a+b := by
  rw [show X*phaseUnit u-1=(X-1)*phaseUnit u+(phaseUnit u-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,phase_norm_one,mul_one]
  exact add_le_add h ((phase_unit_le _).trans hu)

theorem PhysicalPair.cubic_near (h : PhysicalPair p x z t U V)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (hd : 0 < saddleLoss p x)
    (ht : 0 ≤ t) (hb : (p:ℝ)*|t| ≤ 2) :
    ‖cubicGap p x z t U V-1‖ ≤ 3/2*p*t := by
  have hg := Density.gap_pos (p:=p) hx hz
  have hm := Density.mean_nonneg hp hx hu
  have ha : ‖(U-V)/(Density.gap p z x:ℂ)-1‖ ≤ (p:ℝ)*t := by
    rw [div_sub_one (Complex.ofReal_ne_zero.mpr hg.ne'),norm_div,Complex.norm_of_nonneg hg.le,
      div_le_iff₀ hg]
    have hh := (h.near hp hx hu hz hb).2
    rw [abs_of_nonneg ht] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [branch_gap_eq hp hx hu hz]
    linarith only [mul_pos (h.rotated hp hx hu hz hb).pos (wave_root_pos hp hx hu hz)]
  have hf : |-(1+Density.mean p x)*t| ≤ (p:ℝ)/2*t := by
    rw [abs_mul,abs_neg,abs_of_nonneg ht,abs_of_nonneg (by positivity : 0 ≤ 1+Density.mean p x)]
    apply mul_le_mul_of_nonneg_right _ ht
    unfold saddleLoss Density.cost at hd
    linarith only [hd]
  exact (cubic_turn ha hf).trans_eq (by ring)

theorem PhysicalPair.cubic_inverse (h : PhysicalPair p x z t U V)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (hb : (p:ℝ)*|t| ≤ 2) :
    cubicRatio p x z t U V*cubicGap p x z t U V=1 ∧
    ‖cubicRatio p x z t U V‖ ≤ 2 := by
  have hg := Density.gap_pos (p:=p) hx hz
  have hn := norm_pos_iff.mp ((half_pos hg).trans_le (h.gap hp hx hu hz hb))
  constructor
  · rw [cubicRatio,cubicGap,mul_mul_mul_comm,div_mul_div_cancel₀ hn,
      div_self (Complex.ofReal_ne_zero.mpr hg.ne'),← phase_join,neg_mul,add_neg_cancel]
    simp [phaseUnit]
  rw [cubicRatio,norm_mul,phase_norm_one,mul_one]
  exact (h.inverse hp hx hu hz hb).1

end Patterns.Weighted.AxisFlow
