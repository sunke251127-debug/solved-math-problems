import Patterns.AxisFlowDoubleRate

/-!
# The normalized count for a fixed starting point

Losing one part in a trillion in the rate costs
less than one part in eight million after taking
any of the powers used here.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem DoubleRoot.estimate (h : DoubleRoot z t e) (hk : 1000000000000000000 ≤ k)
    (hs : k-3 ≤ s) (hs' : s ≤ k+3) (hr : k-3 ≤ r) (hr' : r ≤ k+3) (hj : j ≤ 100004)
    (hn : n=s+r+j+a) :
    (1-1/5000000)*doubleTarget t e k r j ≤ main 2 n s r a z ∧
    main 2 n s r a z ≤ (1+1/1000000000)*doubleTarget t e k r j := by
  obtain ⟨hl,hu⟩ := h.rate_bounds hk hs hs' hr hr' hj
  obtain ⟨ha,hb⟩ := h.bound (by omega : 1000000 ≤ s) (by omega : 50000 ≤ r) hj
  have hv := (Nat.cast_nonneg (α:=ℝ) k).trans (h.rate k)
  have ht : (j:ℝ) ≤ 100004 := by exact_mod_cast hj
  have hw := power_loss (j:=j) (L:=1/8000000) hv
    (by norm_num : (1:ℝ)/1000000000000 ≤ 1) (by linarith only [ht]) hl
  have hd := h.scale r
  have hh : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [doubleTarget,poissonTerm,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ hh,le_div_iff₀ hh,mul_comm (main _ _ _ _ _ _),double_at hn]
  constructor
  · apply le_trans _ ha
    have h₁ : 0 ≤ (1-(1:ℝ)/1000000000)*doubleScale t e r :=
      mul_nonneg (by norm_num) hd.le
    linarith only [mul_le_mul_of_nonneg_left hw h₁,
      mul_nonneg hd.le (pow_nonneg hv j)]
  apply hb.trans
  rw [← mul_assoc (1+1/1000000000) (doubleScale t e r)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.high_pos _ _ _) hu _)
    (by positivity)

end Patterns.Weighted.AxisFlow
