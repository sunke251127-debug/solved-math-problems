import Patterns.AxisFlowFrameLog

/-!
# A fixed approximation for arbitrarily high scores

The order of the logarithmic polynomial does not
depend on the number of slots. The leading root
is nonzero on the full central interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def framePotential (j : ℕ) (A : ℂ) :=
  ((j:ℂ)*(A-1))*frameLog 30 (A-1)

theorem frame_power_estimate (ha : ‖A‖ ≤ 1) (hl : 0 < ‖A‖) (hx : ‖A-1‖ ≤ 1/4)
    (hj : (j:ℝ)*‖A-1‖ ≤ 67) :
    ‖A^j-Complex.exp (framePotential j A)‖ ≤ 2/10^17 := by
  have hh := frame_log_bound hx (Nat.cast_nonneg (α:=ℝ) j) hj
  rw [show 1+(A-1) = A by ring,Complex.ofReal_natCast] at hh
  have he : Complex.exp ((j:ℂ)*Complex.log A) = A^j := by
    rw [Complex.exp_nat_mul,Complex.exp_log (norm_pos_iff.mp hl)]
  have hp : ‖Complex.exp ((j:ℂ)*Complex.log A)‖ ≤ 1 := by
    rw [he,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha
  rw [← he]
  exact frame_exp_diff hp hh

theorem SaddlePoint.potential_size (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    (↑(slotsAt c-1:ℕ):ℝ)*‖A-1‖ ≤ 67 := by
  have ha := (h.central_pair hk ht hh).1
  rw [le_div_iff₀ (mul_pos (by norm_num) (slots_pos c))] at ha
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hv
  have hn : (↑(slotsAt c-1:ℕ):ℝ) ≤ slotsAt c := by exact_mod_cast Nat.sub_le (slotsAt c) 1
  linarith only [ha,hv,mul_le_mul_of_nonneg_right hn (norm_nonneg (A-1))]

theorem SaddlePoint.leading_power (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A^(slotsAt c-1)-Complex.exp (framePotential (slotsAt c-1) A)‖ ≤ 2/10^17 := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨ha,hl⟩ := h.close hk ht hh
  have hv := (hh.cut (show 0 < c.p from c.hp) hx hu h.weight).1
  exact frame_power_estimate (hv.trans (wave_decay hu (arc_norm hx.le t)).2)
    (lt_of_lt_of_le (by norm_num) hl) ha (h.potential_size hk ht hh)

end Patterns.Weighted.AxisFlow
