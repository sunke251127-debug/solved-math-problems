import Patterns.EventualLog
import Patterns.EventualThreshold

/-! Single crossing of the critical correction along odd scores. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Low

private theorem logRatio_multi {m : ℕ} {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    logRatio (multi m x) = (m:ℝ)*logRatio x := by
  have h := (frac_mem hx hu).1
  have h' : (1+multi m x)/(1-multi m x) = (1/(frac x))^m := by
    rw [div_pow,one_pow,multi]
    generalize frac x = a at *
    unfold frac
    field_simp
    ring
  rw [logRatio,h',Real.log_pow,logRatio,frac,one_div,inv_div]

namespace Critical
variable {j k : ℕ} {t u : ℝ} (h : Critical j t)
include h

theorem tilt_quotient :
    tilt j t = quotient (multi (j+1) (theta t)) / quotient (theta t) := by
  obtain ⟨hx,hu⟩ := theta_mem h.pos
  have hv := (multi_mem (Nat.succ_pos j) hx hu).1
  have he := logRatio_pos hx hu
  rw [tilt,quotient,quotient,logRatio_multi hx hu,Nat.cast_succ]
  field_simp

theorem tilt_lt (g : Critical k u) (hlt : j < k) : tilt j t < tilt k u := by
  obtain ⟨a,b⟩ := theta_mem h.pos
  obtain ⟨c,d⟩ := theta_mem g.pos
  obtain ⟨e,f⟩ := multi_mem (Nat.succ_pos j) a b
  obtain ⟨i,l⟩ := multi_mem (Nat.succ_pos k) c d
  have hx := quotient_strict ⟨c,d⟩ ⟨a,b⟩ (h.theta_lt g hlt)
  have hy := quotient_strict ⟨e,f⟩ ⟨i,l⟩ (h.multi_lt g hlt)
  rw [h.tilt_quotient,g.tilt_quotient]
  exact (div_lt_div_of_pos_right hy (quotient_pos a b)).trans
    (div_lt_div_of_pos_left (quotient_pos i l) (quotient_pos c d) hx)

theorem threshold_lt (g : Critical k u) (hlt : j < k) : threshold j t < threshold k u := by
  have hj : 0 < (j:ℝ) := by have := h.odd; exact_mod_cast (show 0 < j by omega)
  have hj' : (j:ℝ) < k := by exact_mod_cast hlt
  have hk : 0 < (k:ℝ) := hj.trans hj'
  have hm : (j:ℝ)/(j+2) < (k:ℝ)/(k+2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hx := pow_lt_pow_left₀ (h.theta_lt g hlt) (theta_mem g.pos).1.le (by decide : 2≠0)
  have he := sub_lt_sub (h.tilt_lt g hlt) hx
  unfold threshold
  have h' := (mul_lt_mul_of_pos_right hm (sub_pos.mpr h.tilt_lower)).trans
    (mul_lt_mul_of_pos_left he (by positivity))
  linarith only [h',hx]

theorem lower_log :
    Real.log ((j:ℝ)+1) ≤ tilt j t * quotient (3/4) := by
  obtain ⟨a,b⟩ := theta_mem h.pos
  obtain ⟨c,d⟩ := multi_mem (Nat.succ_pos j) a b
  let v := multi (j+1) (theta t)
  have hv : 0 < v := c
  have hu : v < 1 := d
  have he := h.fraction_eq
  change ((j:ℝ)+1)*(1-v^2) = v^2*(1-theta t^2) at he
  have ha : (j:ℝ)+1 ≤ (1+v)/(1-v) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have h₁ : v^2 ≤ v := by nlinarith
    apply (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ 1)
      (by positivity : 0 ≤ (j:ℝ)+1)).trans
    rw [he]
    nlinarith [sq_nonneg (v*theta t)]
  have hb : theta t < 3/4 := by
    nlinarith only [a,h.bound_theta,show 0 ≤ (j:ℝ)*theta t^2 by positivity]
  have hc := quotient_strict ⟨a,b⟩ ⟨by norm_num,by norm_num⟩ hb
  have hd : logRatio v ≤ quotient v := le_div_iff₀ hv |>.mpr
    (mul_le_of_le_one_right (logRatio_pos hv hu).le hu.le)
  refine (Real.log_le_log (by positivity) ha).trans (hd.trans ?_)
  rw [h.tilt_quotient]
  exact le_trans (div_mul_cancel₀ (quotient v) (quotient_pos a b).ne').symm.le
    (mul_le_mul_of_nonneg_left hc.le (div_nonneg (quotient_pos hv hu).le (quotient_pos a b).le))

theorem above {P : ℕ} (hlarge : 3*((P:ℝ)+3)*quotient (3/4) < Real.log ((j:ℝ)+1)) :
    (P:ℝ) < threshold j t := by
  have hq : 0 < quotient (3/4) := quotient_pos (by norm_num) (by norm_num)
  have ht := lt_of_mul_lt_mul_right (hlarge.trans_le h.lower_log) hq.le
  have hi : 1 ≤ (j:ℝ) := by have := h.odd; exact_mod_cast (show 1 ≤ j by omega)
  have hh : (1:ℝ)/3 ≤ (j:ℝ)/(j+2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨hx,hu⟩ := theta_mem h.pos
  unfold threshold
  have h' := mul_le_mul_of_nonneg_right hh (sub_pos.mpr h.tilt_lower).le
  nlinarith only [h',ht,show theta t^2 < 1 by nlinarith]

end Critical
end Patterns.Weighted.Eventual
