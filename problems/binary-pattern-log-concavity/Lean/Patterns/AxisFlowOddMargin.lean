import Patterns.AxisFlowExpense
import Patterns.AxisFlowBoost

/-!
# The strict diagonal margin covers the odd shift

At width at least 55 the cost 6/n is less than p/(8n).
All slots and orders here are actual indices of the rows.
No comparison with a smaller reference index is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x : ℝ}

theorem expense_paid (hp : 55 ≤ p) (hn : 0 < n) (hx : 0 ≤ x) (hu : x ≤ 506)
    (hi : 279 ≤ i) (ho : i%2=1) (hs : 165*s ≤ n) (hd : s ≤ i+1) :
    (1-(p:ℝ)/(8*n)) * (1+loss i (x/(keep n s)^2)) ≤ 1+loss i x := by
  have he : 6/(n:ℝ) ≤ p/(8*(n:ℝ)) := by
    have hw : (55:ℝ) ≤ p := by exact_mod_cast hp
    rw [show (p:ℝ)/(8*n)=(p/8)/(n:ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hh : 0 ≤ loss i (x/(keep n s)^2) := by unfold loss; positivity
  have ht := mul_nonneg (show 0 ≤ (p:ℝ)/(8*n) by positivity) hh
  linarith only [expense hi ho hx hu hn hs hd,he,ht]

theorem odd_margin (m : Model Z) (hp : 55 ≤ p)
    (hi : 279 ≤ 2*j+1) (ha : Room p (2*j+2) n (2*j+2) 0)
    (hs : s ≤ 2*j+2) (hd : 165*s ≤ n) (hc : Half p n (2*j+1) 0 s)
    (hu : m.z/(p:ℝ)^2 ≤ 506) :
    (1-(p:ℝ)/(8*n))*(tier m p n (2*j) 0 s * tier m p n (2*j+2) 0 s) ≤
    (1+loss (2*j+1) (m.z/(p:ℝ)^2)) * tier m p n (2*j+1) 0 s ^ 2 := by
  have hr : 1 ≤ 2*j+2 := by omega
  have hp' : 1 ≤ p := by omega
  have hn := room_pos hp' hr ha
  have ht := keep_bounds hn hd
  have he := odd_boost m (by omega : 4 ≤ p) hr (by omega : 2*j ≤ 2*j+2)
    ha hs hc (by linarith [ht.1])
  have hl : p ≤ n := by
    have hw := ha.step (by omega : 0+p ≤ 0+p)
    simpa using hw.le
  have hv : 0 ≤ 1-(p:ℝ)/(8*n) := by
    have hh : (p:ℝ) ≤ n := by exact_mod_cast hl
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  rw [mul_pow,div_mul_eq_div_div] at he
  have hx : 0 ≤ m.z/(p:ℝ)^2 := div_nonneg m.hz (sq_nonneg _)
  have hw := expense_paid hp hn hx hu hi (by omega) hd hs
  apply le_trans (mul_le_mul_of_nonneg_left he hv)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

end Patterns.Weighted.AxisFlow
