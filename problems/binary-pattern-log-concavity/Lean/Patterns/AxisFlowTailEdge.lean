import Patterns.AxisFlowLooseCut

/-!
# Near-support estimates at widths six through seventeen

With the activity at most linear in the actual
score, three powers of the distance factor are
enough. Increasing the score ceiling keeps the
same physical arc and variance thresholds.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_edge (hp : 6 ≤ c.p) (hk : 10^40 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 60000000000*c.k) (hn : c.n ≤ 2*c.k+10000000000000) :
    1 < c.gap z := by
  have hh : (10:ℝ)^40 ≤ c.k := by exact_mod_cast hk
  apply edge_rule (by omega : 4 ≤ c.p) (by decide : 3 ≤ 10000000000000) hz
    (w:=6000000000000) (j:=3) (by norm_num) (by linarith only [hh]) (by omega) _ hn
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh 2) (Nat.cast_nonneg c.k)
  norm_num at hs ⊢
  linarith only [hs,hh,ht]

theorem SaddleAt.tail_edge_length (h : SaddleAt c z x) (hp : 6 ≤ c.p)
    (hu : c.p ≤ 54) (hk : 10^40 ≤ c.k) (hz : 0 < z) (ht : z ≤ 60000000000*c.k)
    (hm : (slotsAt c:ℝ)*x ≤ 3000000000000) :
    c.n ≤ 2*c.k+10000000000000 := by
  have hx := h.1.1
  have hr : (10:ℝ)^40 ≤ c.k := by exact_mod_cast hk
  have hl : (c.k:ℝ)*x ≤ 3000000000000 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (slot_range c).1) hx.le).trans hm
  have hb : x ≤ 1/10^20 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hr hx.le]
  have hs : (c.p:ℝ) ≤ 54 := by exact_mod_cast hu
  have he : 6*z*(c.p:ℝ)*x^(c.p-3) ≤ 1 := by
    calc
      _ ≤ 6*(60000000000*(c.k:ℝ))*54*x^3 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hs
          (by positivity) (by positivity))
          (pow_le_pow_of_le_one hx.le h.1.2.le (by omega)) (by positivity) (by positivity)
      _ = 19440000000000*((c.k:ℝ)*x)*x^2 := by ring
      _ ≤ 19440000000000*(3000000000000:ℝ)*(1/10^20)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
          (pow_le_pow_left₀ hx.le hb 2) (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have h₁ := h.edge_length (edge_speed (by omega) hx (hb.trans (by norm_num)) hz he) hm
  exact_mod_cast (show (c.n:ℝ) ≤ 2*(c.k:ℝ)+10000000000000 by linarith only [h₁])

end Patterns.Weighted.AxisFlow
