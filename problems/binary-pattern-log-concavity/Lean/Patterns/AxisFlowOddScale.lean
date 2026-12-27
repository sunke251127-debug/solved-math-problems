import Patterns.AxisFlowScaledTerms
import Patterns.FiniteAxisOrder

/-!
# Odd-gap monotonicity along a sloping line

The allowed increase in activity is the ratio of the
column indices plus two. A product representation of
the loss makes both factors monotone along this line.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Low Switch

variable {l i M m r j : ℕ} {x y u : ℝ}

theorem column_size (hm : m ≤ l) :
    (2*(l:ℝ)+3)*((m:ℝ)+1)^2 ≤ (2*(m:ℝ)+3)*((l:ℝ)+1)^2 := by
  have ht : (m:ℝ) ≤ l := by exact_mod_cast hm
  have hn : 0 ≤ 2*(l:ℝ)*m+3*l+3*m+4 := by positivity
  linarith only [mul_nonneg (sub_nonneg.mpr ht) hn]

theorem column_line (hm : m ≤ l) (hx : 0 < x) (hy : x ≤ y)
    (h : (2*(m:ℝ)+3)*y ≤ (2*(l:ℝ)+3)*x) :
    ((l:ℝ)+1)/Slope.odd (1/y) l ≤ ((m:ℝ)+1)/Slope.odd (1/x) m := by
  have hy' := hx.trans_le hy
  have hs := one_div_le_one_div_of_le hx hy
  have hv : ((m:ℝ)+1)^2*(1/x) ≤ ((l:ℝ)+1)^2*(1/y) := by
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,
      div_le_div_iff₀ hx hy']
    apply le_of_mul_le_mul_left _ (show 0 < 2*(m:ℝ)+3 by positivity)
    linarith only [mul_le_mul_of_nonneg_right (column_size hm) hx.le,
      mul_le_mul_of_nonneg_right h (sq_nonneg ((m:ℝ)+1))]
  rw [div_le_div_iff₀ (Slope.odd_pos (by positivity) _) (Slope.odd_pos (by positivity) _)]
  exact inverse_scale hm (by positivity) hs hv

theorem odd_decompose (l : ℕ) (hx : 0 < x) :
    oddGap (2*l+1) x = scale 1 (2*l+1) -
      4*(x/(2*(l:ℝ)+3))*(((l:ℝ)+1)/Slope.odd (1/x) l)^2 := by
  have ho := Slope.odd_pos (by positivity : 0 < 1/x).le l
  rw [oddGap,Slope.loss_value hx,scale]
  push_cast
  field_simp
  <;> ring

theorem odd_line (hm : m ≤ l) (hx : 0 ≤ x) (hy : x ≤ y)
    (h : (2*(m:ℝ)+3)*y ≤ (2*(l:ℝ)+3)*x) :
    oddGap (2*m+1) x ≤ oddGap (2*l+1) y := by
  have ht : scale 1 (2*m+1) ≤ scale 1 (2*l+1) := by
    rcases hm.eq_or_lt with rfl|hu
    · exact le_rfl
    exact (Joint.scale_strict (by omega)).le
  rcases hx.eq_or_lt with he|he
  · have hz : y=0 := by
      rw [← he,mul_zero] at h
      nlinarith only [h,hy,he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (hx.trans hy)]
    simpa [← he,hz,oddGap,loss] using ht
  have hf := he.trans_le hy
  rw [odd_decompose m he,odd_decompose l hf]
  apply sub_le_sub ht
  have hu : y/(2*(l:ℝ)+3) ≤ x/(2*(m:ℝ)+3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  have ho := Slope.odd_pos (by positivity : 0 < 1/y).le l
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
    (pow_le_pow_left₀ (by positivity) (column_line hm he hy h) 2)
    (sq_nonneg _) (by positivity)

end Patterns.Weighted.AxisFlow
