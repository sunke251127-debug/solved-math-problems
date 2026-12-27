import Patterns.AxisFlowPairGrowth

/-!
# One candidate for a negative adjacent minor

For the convolution of two ordinary steps plus an arbitrary
multiple of a double tile, the only possible bad triple of
lengths starts at p. To the right of that triple the second
difference of the double tile is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {p n : ℕ} {z : ℝ}

theorem cap_height (p n : ℕ) : cappedPair p n ≤ (p:ℝ) := by
  have h (t : ℕ) : capped p t ≤ unitPart t := by
    unfold capped unitPart
    split_ifs <;> first | omega | norm_num
  have ht : cappedPair p n ≤ step p n := by
    unfold cappedPair step convolve
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) ((capped_kernel p).nn _)
  apply ht.trans
  cases n with
  | zero => rw [(step_kernel p).zero]; positivity
  | succ n => rw [step_value]; exact_mod_cast min_le_right n p

theorem half_sum (p : ℕ) :
    2*partialPair p (p+1) = (p:ℝ)*(p-1) := by
  have ht := pair_step p (p+1)
  rw [pair_low _ _ (by omega),pair_low _ _ (by omega),unit_choose,unit_choose,
    Nat.choose_succ_succ,Nat.cast_add,Nat.cast_choose_two] at ht
  linarith only [ht]

theorem mixed_sign (hn : p < n) :
    domino p n*cappedPair p n ≤ 2*partialPair p n := by
  have hh : 0 ≤ partialPair p n := convolve_nn unit_kernel.nn
    (convolve_nn (capped_kernel _).nn (capped_kernel _).nn) _
  rcases lt_or_ge (2*p) n with hs|hs
  · rw [cap_stop hs,mul_zero]
    positivity
  have hl : domino p n ≤ (p:ℝ)-1 := by
    rw [domino_at,← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    exact_mod_cast (show n-p-1 ≤ p-1 by omega)
  calc
    _ ≤ ((p:ℝ)-1)*p := mul_le_mul hl (cap_height p n)
      (convolve_nn (capped_kernel p).nn (capped_kernel p).nn _)
      ((domino_nn p n).trans hl)
    _ = 2*partialPair p (p+1) := by rw [half_sum,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (partial_mono p hn) (by norm_num)

theorem pair_plain (p n : ℕ) :
    (step p ⊛ step p) n*(step p ⊛ step p) (n+2) ≤ (step p ⊛ step p) (n+1)^2 := by
  rw [sq]
  exact ((step_kernel p).product (step_kernel p)).cross n (n+1) 1 (by omega)

theorem after_crest (hn : p < n) (hz : 0 ≤ z) :
    pair p z n * pair p z (n+2) ≤ pair p z (n+1)^2 := by
  have hd : domino p (n+2) = domino p n+2 := by
    rw [domino_at,domino_at,show n+2-p-1=n-p-1+2 by omega,Nat.cast_add,Nat.cast_ofNat]
  have he : domino p (n+1) = domino p n+1 := by
    rw [domino_at,domino_at,show n+1-p-1=n-p-1+1 by omega,Nat.cast_add,Nat.cast_one]
  have hq : partialPair p (n+1)=partialPair p n+cappedPair p n := unit_step _ _
  have ht := pair_plain p n
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,hd]
  rw [pair_step p (n+1),pair_step p n,hq] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left (mixed_sign hn) hz,sq_nonneg z]

theorem before_crest (hn : n < p) (z : ℝ) :
    pair p z n * pair p z (n+2) ≤ pair p z (n+1)^2 := by
  have he (i : ℕ) (hi : i ≤ p+1) : pair p z i = (step p ⊛ step p) i := by
    simp [pair,domino_at,show i-p-1=0 by omega]
  rw [he n (by omega),he _ (by omega),he _ (by omega)]
  exact pair_plain p n

end Patterns.Weighted.AxisFlow
