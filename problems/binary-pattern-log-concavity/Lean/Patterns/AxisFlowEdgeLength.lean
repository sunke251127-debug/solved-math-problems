import Patterns.AxisFlowEdgeSpeed
import Patterns.AxisFlowFullRadius

/-!
# From a small scaled radius back to the word length

The balance equation retains the two orientation offsets.
An error of at most two letters suffices when passing
from the slot count to the original score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem SaddleAt.edge_length (h : SaddleAt c z x)
    (hs : AxisPressure.speed c.p z x ≤ 2+3*x) (hm : (slotsAt c:ℝ)*x ≤ y) :
    (c.n:ℝ) ≤ 2*(c.k:ℝ)+2+3*y := by
  have hn : c.n ≤ usable c+1 := by
    unfold usable offset
    split <;> omega
  obtain ⟨hl,ht,hv⟩ := slot_range c
  have hr : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (show slotsAt c ≤ c.k+1 by omega)
  have ha : (c.n:ℝ) ≤ (usable c:ℝ)+1 := by exact_mod_cast hn
  linarith only [ha,h.balance,hr,hm,mul_le_mul_of_nonneg_right hs (slots_pos c).le]

theorem SaddleAt.compact_length (h : SaddleAt c z x) (hp : 4 ≤ c.p)
    (hu : c.p ≤ 54) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 < z) (ht : z ≤ 1187800)
    (hm : (slotsAt c:ℝ)*x ≤ y) (hy : y ≤ 3000000) :
    (c.n:ℝ) ≤ 2*(c.k:ℝ)+2+3*y := by
  have hx := h.1.1
  have hr : (1000000000000000000:ℝ) ≤ slotsAt c := by
    exact_mod_cast hk.trans (slot_range c).1
  have hb : x ≤ 1/10^9 := by
    linarith only [hm,hy,mul_le_mul_of_nonneg_right hr hx.le]
  have hw : x^(c.p-3) ≤ 1/10^9 := by
    have hh := pow_le_pow_of_le_one hx.le h.1.2.le (show 1 ≤ c.p-3 by omega)
    rw [pow_one] at hh
    exact hh.trans hb
  apply h.edge_length _ hm
  apply edge_speed (by omega) hx (hb.trans (by norm_num)) hz
  have hs : (c.p:ℝ) ≤ 54 := by exact_mod_cast hu
  have hl := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 6)) hs (by positivity) (by norm_num)) hw
    (by positivity) (by norm_num)
  exact hl.trans (by norm_num)

end Patterns.Weighted.AxisFlow
