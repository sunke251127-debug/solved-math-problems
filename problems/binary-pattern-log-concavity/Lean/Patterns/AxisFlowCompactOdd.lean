import Patterns.AxisFlowCompactExpense

/-!
# The odd comparison with the actual activity

Use the length correction in the diagonal estimate
to return from the shifted argument to z divided
by the square of the actual width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem deep_paid (hp : 1 ≤ p) (hn : 0 < n) (hx : 0 ≤ x) (hu : x/(keep n s)^2 ≤ 3000000)
    (hi : 1000000000000000000 ≤ i) (hs : 12*s ≤ n) (hd : s ≤ i+1) :
    (1-(p:ℝ)/(8*n)) * (1+loss i (x/(keep n s)^2)) ≤ 1+loss i x := by
  have he : (1/8)/(n:ℝ) ≤ p/(8*(n:ℝ)) := by
    have hw : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [show (p:ℝ)/(8*n)=(p/8)/(n:ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hh : 0 ≤ loss i (x/(keep n s)^2) := by unfold loss; positivity
  have ht := mul_nonneg (show 0 ≤ (p:ℝ)/(8*n) by positivity) hh
  linarith only [extended_expense hi hx hu hn hs hd,he,ht]

theorem compact_paid (hp : 4 ≤ p) (hn : 0 < n) (hx : 0 ≤ x) (hu : x/(keep n s)^2 ≤ 1530650)
    (hi : 1000000000000000000 ≤ i) (hs : 12*s ≤ n) (hd : s ≤ i+1) :
    (1-(p:ℝ)/(8*n)) * (1+loss i (x/(keep n s)^2)) ≤ 1+loss i x :=
  deep_paid (by omega) hn hx (hu.trans (by norm_num)) hi hs hd

theorem deep_odd_margin (m : Model Z) (hp : 1 ≤ p)
    (hi : 1000000000000000000 ≤ 2*j+1) (ha : DeepRoom p (2*j+2) n (2*j+2) 0)
    (hs : s ≤ 2*j+2) (hd : 12*s ≤ n) (hc : Half p n (2*j+1) 0 s)
    (hu : m.z ≤ 1530650) :
    (1-(p:ℝ)/(8*n))*(tier m p n (2*j) 0 s * tier m p n (2*j+2) 0 s) ≤
    (1+loss (2*j+1) (m.z/(p:ℝ)^2)) * tier m p n (2*j+1) 0 s ^ 2 := by
  have hr : 1 ≤ 2*j+2 := by omega
  have hp' : 1 ≤ p := by omega
  have hn := room_pos hp' hr ha.basic
  have ht := compact_keep hn hd
  have he := deep_odd_boost m (by omega : 1 ≤ p) hr (by omega : 2*j ≤ 2*j+2)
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
  have hb := extended_argument hp hu hn hd
  rw [mul_pow,div_mul_eq_div_div] at hb
  have hw := deep_paid hp hn hx hb hi hd hs
  apply le_trans (mul_le_mul_of_nonneg_left he hv)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

theorem compact_odd_margin (m : Model Z) (hp : 4 ≤ p)
    (hi : 1000000000000000000 ≤ 2*j+1) (ha : Room p (2*j+2) n (2*j+2) 0)
    (hs : s ≤ 2*j+2) (hd : 12*s ≤ n) (hc : Half p n (2*j+1) 0 s)
    (hu : m.z ≤ 1530650) :
    (1-(p:ℝ)/(8*n))*(tier m p n (2*j) 0 s * tier m p n (2*j+2) 0 s) ≤
    (1+loss (2*j+1) (m.z/(p:ℝ)^2)) * tier m p n (2*j+1) 0 s ^ 2 :=
  deep_odd_margin m (by omega) hi (ha.deep hp) hs hd hc hu

end Patterns.Weighted.AxisFlow
