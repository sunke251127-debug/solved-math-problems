import Patterns.AxisFlowSlopeError

/-!
# From a quartic perturbation to an error in the quotient

The central normalized count is at least 0.99. Its
fourth power pays for the division in the slope
without needing an additional estimate for the mass.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

theorem SlopeSample.transfer (h : SlopeSample F G H B D C I E)
    (hv : AbsBound v (1/45)) (hy : AbsBound (1/t^2) (E/100))
    (ha : AbsBound (((k:ℝ)+1)/t^2-1) (E/100))
    (hs : coreQuartic k t v F G H = F.mid^4*w) :
    |w-slopeTarget B D C I v| ≤ 7*E := by
  have hm := h.weighted_error hv hy ha
  have hh : 6/7 ≤ F.mid^4 := (by norm_num : (6:ℝ)/7 ≤ (99/100)^4).trans
    (pow_le_pow_left₀ (by norm_num) h.lower 4)
  have hf : 0 < F.mid^4 := lt_of_lt_of_le (by norm_num) hh
  rw [AbsBound,← quartic_blocks,hs,← mul_sub,abs_mul,abs_of_pos hf] at hm
  apply le_of_mul_le_mul_left _ hf
  linarith only [hm,mul_le_mul_of_nonneg_right hh h.size]

theorem slope_rounding (hk : 1000000000000000000 ≤ c.k) (he : 1/10^10 ≤ E) :
    AbsBound (1/saddleScale c^2) (E/100) ∧
      AbsBound (((c.k:ℝ)+1)/saddleScale c^2-1) (E/100) := by
  obtain ⟨hl,hm,hs⟩ := slot_range c
  have ht : (1000000000000000000:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans hl
  have hw : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by exact_mod_cast (show slotsAt c ≤ c.k+1 by omega)
  have hv : (c.k:ℝ) ≤ slotsAt c := Nat.cast_le.mpr hl
  have hp := slots_pos c
  have hh := mul_le_mul he ht (by norm_num) (by linarith only [he])
  rw [saddle_scale_sq]
  constructor
  · rw [AbsBound,abs_of_pos (by positivity),div_le_iff₀ hp]
    linarith only [hh]
  rw [AbsBound,abs_of_nonneg (sub_nonneg.mpr ((one_le_div hp).mpr hw)),
    sub_le_iff_le_add,div_le_iff₀ hp]
  linarith only [hh,hv]

end Patterns.Weighted.AxisFlow
