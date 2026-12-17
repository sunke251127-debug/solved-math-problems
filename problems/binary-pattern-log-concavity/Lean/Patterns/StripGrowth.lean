import Patterns.StripEnough

/-! The remaining estimates have two increasing parameters.
After division by one factor of the base, both sides can be compared
at their first value. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

private theorem larger_base {a b h : ℝ} {j : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h)
    (hj : 1 ≤ j)
    (ht : 15*(a+h)*((j:ℝ)+1)*(j+2)*(a+h+1) ≤ (a^j)^2) :
    15*(b+h)*((j:ℝ)+1)*(j+2)*(b+h+1) ≤ (b^j)^2 := by
  have ha' : 0 < a := by linarith
  have hb : 0 < b := ha'.trans_le hab
  have h1 : a*(b+h) ≤ b*(a+h) := by nlinarith
  have h2 : a*(b+h+1) ≤ b*(a+h+1) := by nlinarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : b*a^j ≤ a*b^j := by
    obtain _|j := j
    · omega
    rw [pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le hab j)
      (mul_pos ha' hb).le]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha')
  linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 15*((j:ℝ)+1)*(j+2) by positivity),
    mul_le_mul_of_nonneg_left ht (sq_nonneg b),pow_le_pow_left₀ (by positivity) h4 2]

theorem larger {a b h : ℝ} {j k : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h)
    (hj : 1 ≤ j) (hk : j ≤ k)
    (ht : 15*(a+h)*((j:ℝ)+1)*(j+2)*(a+h+1) ≤ (a^j)^2) :
    15*(b+h)*((k:ℝ)+1)*(k+2)*(b+h+1) ≤ (b^k)^2 := by
  have hb : 2 ≤ b := ha.trans hab
  induction k,hk using Nat.le_induction with
  | base => exact larger_base ha hab hh hj ht
  | succ k _ ih =>
    have h1 : 0 ≤ b+h := by linarith
    have h2 : (k:ℝ)+3 ≤ 4*(k+1) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    rw [Nat.cast_succ,pow_succ b k,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h2 (show
        0 ≤ 15*(b+h)*((k:ℝ)+2)*(b+h+1) by positivity),ih,
      mul_le_mul_of_nonneg_left (show 4 ≤ b^2 by nlinarith) (sq_nonneg (b^k))]

namespace Window
variable (w : Window)

theorem odd_large (i : ℕ) (hi : w.j=2*i+1)
    (h : 7 ≤ w.j ∨ (4 ≤ w.p ∧ 5 ≤ w.j) ∨ (6 ≤ w.p ∧ 3 ≤ w.j)) : w.target := by
  have h3 : (3:ℝ) ≤ w.p := by exact_mod_cast w.hp
  apply w.odd_power i hi
  have ho (a : ℝ) (j : ℕ) (ha : 2 ≤ a) (hb : a+1 ≤ (w.p:ℝ)) (hj : 1 ≤ j) (hk : j ≤ w.j)
      (ht : 15*(a+1)*((j:ℝ)+1)*(j+2)*(a+1+1) ≤ (a^j)^2) :
      15*(w.p:ℝ)*((w.j:ℝ)+1)*(w.j+2)*((w.p:ℝ)+1) ≤ (((w.p:ℝ)-1)^w.j)^2 := by
    simpa only [sub_add_cancel] using larger ha (by linarith : a ≤ (w.p:ℝ)-1)
      zero_le_one hj hk ht
  rcases h with h|⟨hp,h⟩|⟨hp,h⟩
  · exact ho 2 7 (by norm_num) (by linarith) (by decide) h (by norm_num)
  · exact ho 3 5 (by norm_num) (by norm_num; exact_mod_cast hp) (by decide) h (by norm_num)
  · exact ho 5 3 (by norm_num) (by norm_num; exact_mod_cast hp) (by decide) h (by norm_num)

theorem even_large (i : ℕ) (hi : w.j=2*i) (h : 4 ≤ w.j) : w.target := by
  have h3 : (3:ℝ) ≤ w.p := by exact_mod_cast w.hp
  apply w.even_sufficient i hi
  have ht := larger (by norm_num : (2:ℝ) ≤ 3) h3 (by norm_num : (0:ℝ) ≤ 0)
    (by decide : 1 ≤ 4) h (by norm_num)
  simp only [add_zero] at ht
  apply le_trans (mul_le_mul_of_nonneg_left w.E_top (by positivity))
  apply ht.trans
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith)
    (by unfold r; omega : w.j ≤ w.r)) _

end Window

end Patterns.Weighted.Strip
