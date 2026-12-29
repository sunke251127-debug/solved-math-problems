import Patterns.AxisFlowMarkScale

/-!
# The multiplier between consecutive scores

Its modulus is at most one. Each of its two
factors moves by at most the width times the
absolute angle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem mark_product (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (ha : ‖U-1‖ ≤ w) (hb : ‖V-1‖ ≤ w) :
    ‖U*V‖ ≤ 1 ∧ ‖U*V-1‖ ≤ 2*w := by
  have hh := norm_add_le (U*(V-1)) (U-1)
  rw [show U*(V-1)+(U-1)=U*V-1 by ring,norm_mul] at hh
  rw [norm_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hu).trans hv,
    by linarith only [hh,ha,hb,mul_le_of_le_one_left (norm_nonneg (V-1)) hu]⟩

theorem SaddlePoint.mark_adjacent (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) V) :
    let Y := A*phaseUnit (AxisPressure.speed c.p z x*t)
    ‖Y‖ ≤ 1 ∧ saddleScale c*‖Y-1‖ ≤ 2*markWidth c t := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hp := wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : A*phaseUnit (AxisPressure.speed c.p z x*t) =
      phaseFree x t*(phaseNative c.p x z t A/Density.root c.p z x) := by
    rw [← h.frame_y,phaseFree,Density.base,Complex.ofReal_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hm : ‖phaseFree x t‖ ≤ 1 := by
    rw [phase_free_norm hx hu]
    exact (wave_decay hu (arc_norm hx.le _)).2
  have hv : ‖phaseNative c.p x z t A/Density.root c.p z x‖ ≤ 1 := by
    rw [norm_div,Complex.norm_of_nonneg hp.le,div_le_one hp]
    exact hh.bound (show 0 < c.p from c.hp) hx hu h.weight
  have ha := (mark_free_step hx hu t).trans
    (mul_le_mul_of_nonneg_right (h.geom_bound hr) (abs_nonneg _))
  have hb : ‖phaseNative c.p x z t A/Density.root c.p z x-1‖ ≤ (c.p:ℝ)*|t| := by
    rw [div_sub_one hn,norm_div,Complex.norm_of_nonneg hp.le,div_le_iff₀ hp]
    exact (hh.near (show 0 < c.p from c.hp) hx hu h.weight ht).1
  dsimp only
  rw [he]
  obtain ⟨hy,hl⟩ := mark_product hm hv ha hb
  exact ⟨hy,(mul_le_mul_of_nonneg_left hl (saddle_scale_pos c).le).trans_eq
    (by unfold markWidth; ring)⟩

end Patterns.Weighted.AxisFlow
