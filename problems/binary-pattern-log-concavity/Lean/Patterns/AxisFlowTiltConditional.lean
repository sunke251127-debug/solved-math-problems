import Patterns.AxisFlowTiltControl

/-!
# Variance and location of the conditional mean

The conditioning still leaves a positive next row.
The free mean is compared with the geometric length
after including the binomial order in both quantities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

variable {F : OffsetSum}

theorem weighted_nn (h : Monotone F) (n s : ℕ) : 0 ≤ weightedRow F n s := by
  rw [weightedRow,← F.map_zero]
  apply h
  intro a
  change 0 ≤ shifted n s a
  unfold shifted
  split <;> positivity

theorem Concentrated.center (h : Concentrated F n s q M v) :
    89/100*M ≤ M-s-1/2 := by linarith only [h.toTilt.size,h.toTilt.large]

theorem Concentrated.next_pos (h : Concentrated F n s q M v) :
    0 < weightedRow F n (s+1) := by
  by_contra! hh
  have ht := hh.antisymm (weighted_nn h.mono _ _)
  have he := h.uniform
  rw [around,firstMoment,firstMoment,ht] at he
  have hn := weighted_nn h.mono n (s+1+1)
  have hm := h.pos
  have hx : M^2/2 < (s:ℝ)*(M-s-1/2)^2 := by
    have hs : (256:ℝ) ≤ s := by exact_mod_cast h.order
    have hd := pow_le_pow_left₀ (by positivity) h.center 2
    linarith only [hd,mul_le_mul_of_nonneg_right hs (sq_nonneg (M-s-1/2)),sq_pos_of_pos hm]
  linarith only [he,mul_lt_mul_of_pos_right hx h.row_pos,
    show 0 ≤ (s:ℝ)*(s+1)*(((s+1:ℕ):ℝ)+1)*weightedRow F n (s+1+1) by positivity]

theorem Concentrated.spread_nn (h : Concentrated F n s q M v) :
    0 ≤ spread (weightedRow F n) s := by
  have hh := weighted_nonneg h.mono n s (freeMean (weightedRow F n) s)
  rw [around_eq h.row_pos h.next_pos,sub_self,zero_pow (by decide),add_zero] at hh
  exact nonneg_of_mul_nonneg_left hh h.row_pos

theorem Concentrated.control (h : Concentrated F n s q M v) :
    (s:ℝ)*(spread (weightedRow F n) s+
      (freeMean (weightedRow F n) s-(M-s-1/2))^2) ≤ M^2/2 := by
  have he := h.uniform
  rw [around_eq h.row_pos h.next_pos,← mul_assoc] at he
  exact le_of_mul_le_mul_right he h.row_pos

theorem Concentrated.variance (h : Concentrated F n s q M v) :
    (s:ℝ)*spread (weightedRow F n) s ≤ M^2/2 :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (Nat.cast_nonneg _)).trans h.control

theorem Concentrated.location (h : Concentrated F n s q M v) :
    |freeMean (weightedRow F n) s-(M-s-1/2)| ≤ 9/200*M := by
  have hu : (256:ℝ) ≤ s := by exact_mod_cast h.order
  have he := mul_le_mul_of_nonneg_right hu
    (sq_nonneg (freeMean (weightedRow F n) s-(M-s-1/2)))
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) h.spread_nn
  have hm := h.pos
  by_contra! hh
  have hs := pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hs
  linarith only [hs,ht,he,h.control,sq_nonneg M]

end Patterns.Weighted.AxisFlow
