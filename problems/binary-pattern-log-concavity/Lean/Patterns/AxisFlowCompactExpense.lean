import Patterns.AxisFlowCompactLoss

/-!
# The shifted argument at a large order

Long rows with width at least four retain at least
five sixths of the original single weight. The cost
of the shift decreases inversely with the length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem compact_keep (hn : 0 < n) (hs : 12*s ≤ n) :
    5/6 ≤ keep n s ∧ keep n s ≤ 1 := by
  have ht : 12*(s:ℝ) ≤ n := by exact_mod_cast hs
  unfold keep
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [ht]
  exact sub_le_self _ (by positivity)

theorem compact_argument (hp : 4 ≤ p) (hu : z ≤ 1530650)
    (hn : 0 < n) (hs : 12*s ≤ n) :
    z/((p:ℝ)*keep n s)^2 ≤ 1530650 := by
  have ht : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hh : 1 ≤ (p:ℝ)*keep n s :=
    le_trans (by norm_num : (1:ℝ) ≤ 4*(5/6))
      (mul_le_mul ht (compact_keep hn hs).1 (by norm_num) (by positivity))
  rw [div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hh))]
  exact hu.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hh))

theorem extended_argument (hp : 1 ≤ p) (hu : z ≤ 1530650)
    (hn : 0 < n) (hs : 12*s ≤ n) :
    z/((p:ℝ)*keep n s)^2 ≤ 3000000 := by
  have ht : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hh : 5/6 ≤ (p:ℝ)*keep n s :=
    le_trans (by norm_num : (5:ℝ)/6 ≤ 1*(5/6))
      (mul_le_mul ht (compact_keep hn hs).1 (by norm_num) (by positivity))
  rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hh))]
  linarith only [hu,pow_le_pow_left₀ (by norm_num) hh 2]

theorem extended_expense (hi : 1000000000000000000 ≤ i) (hx : 0 ≤ x)
    (hu : x/(keep n s)^2 ≤ 3000000) (hn : 0 < n) (hs : 12*s ≤ n) (hd : s ≤ i+1) :
    loss i (x/(keep n s)^2) - loss i x ≤ (1/8)/(n:ℝ) := by
  obtain ⟨hk,hk'⟩ := compact_keep hn hs
  have ht : 0 < keep n s := by linarith
  have hv : 0 ≤ x/(keep n s)^2 := by positivity
  have hh := loss_change i hv ht.le hk'
  rw [show keep n s^2*(x/keep n s^2)=x by field_simp] at hh
  apply le_trans hh
  have he : 1-keep n s = 2*(s:ℝ)/n := by unfold keep; ring
  have hd' : (s:ℝ) ≤ i+1 := by exact_mod_cast hd
  have hw : (i:ℝ)*s ≤ ((i:ℝ)+1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) i),
      Nat.cast_nonneg (α:=ℝ) i]
  have hl : 0 ≤ loss i (x/(keep n s)^2) := by unfold loss; positivity
  rw [he,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hw hl,extended_loss hi hv hu]

theorem compact_expense (hi : 1000000000000000000 ≤ i) (hx : 0 ≤ x)
    (hu : x/(keep n s)^2 ≤ 1530650) (hn : 0 < n) (hs : 12*s ≤ n) (hd : s ≤ i+1) :
    loss i (x/(keep n s)^2) - loss i x ≤ (1/2)/(n:ℝ) := by
  have hv := extended_expense hi hx (hu.trans (by norm_num)) hn hs hd
  exact hv.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Patterns.Weighted.AxisFlow
