import Patterns.AxisFlowRelativeLoss
import Patterns.AxisFlowIndexCap

/-!
# Absorbing the relative shift at every activity

If p is at least 32 times the actual binomial order,
the restored diagonal saves more than the possible
relative change of one plus the odd loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Switch Low

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem keep_budget (hn : 0 < n) (hp : 32*s ≤ p) :
    1-(p:ℝ)/(8*n) ≤ keep n s ^ 2 := by
  have hh : 32*(s:ℝ) ≤ p := by exact_mod_cast hp
  have he : 4*(s:ℝ)/n ≤ p/(8*(n:ℝ)) := by
    rw [show (p:ℝ)/(8*n)=(p/8)/(n:ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  unfold keep
  have hh' : 4*(s:ℝ)/n = 2*(2*(s:ℝ)/n) := by ring
  rw [hh'] at he
  linarith only [he,sq_nonneg (2*(s:ℝ)/n)]

theorem large_common {Z : ℝ} (m : Model Z) (hp : 4 ≤ p)
    (ho : r%2=1) (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) (hw : 32*s ≤ p) :
    Common m p n r s (loss r (m.z/(p:ℝ)^2)) := by
  have hn := room_pos (by omega : 1 ≤ p) (by omega : 1 ≤ r+1) (reserve_long hl)
  have hh := keep_width (by omega : 1 < p) hn hl hs
  have hu : 0 < keep n s := by
    by_contra! h
    have ht := hh.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)
    norm_num at ht
  have hx := div_nonneg m.hz (sq_nonneg (p:ℝ))
  have hk : keep n s ≤ 1 := sub_le_self _ (by positivity)
  have hm := stretch ho hx hu hk
  rw [← div_mul_eq_div_div,← mul_pow] at hm
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  have hR : 1 ≤ 2*j+2 := by omega
  have ha : Room p (2*j+2) n (2*j+2) 0 := (reserve_long hl).fewer (by omega)
  have hb := ha.fewer (by omega : 2*j ≤ 2*j+2)
  have he := odd_boost m hp hR (by omega : 2*j ≤ 2*j+2) ha hs (half_long hp hl hs) hu
  have hf := tier_pos m (by omega : 1 ≤ p) hb (show s ≤ 2*(2*j+2) by omega)
  have hg := tier_pos m (by omega : 1 ≤ p) ha (show s ≤ 2*(2*j+2) by omega)
  unfold Common
  apply le_trans (mul_le_mul_of_nonneg_right (keep_budget hn hw) (mul_pos hf hg).le)
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

theorem large_odd (hp : 4 ≤ c.p) (hl : LongWord c) (hw : 32*orderAt c ≤ c.p)
    (ho : slotsAt c % 2 = 1) (hz : 0 ≤ z) :
    oddGap (slotsAt c) (z/(c.p:ℝ)^2) < c.gap z := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hh := large_common (c.atWeight z hz).model hp ho
    (n:=usable c) hl (by omega : orderAt c ≤ slotsAt c+1) hw
  exact (target_odd (div_nonneg hz (sq_nonneg _)) hr hs ht).trans_lt
    (word_diagonal c hz hp hl hh)

end Patterns.Weighted.AxisFlow
