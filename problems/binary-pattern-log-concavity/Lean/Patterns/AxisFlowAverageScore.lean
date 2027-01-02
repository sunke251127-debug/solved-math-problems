import Patterns.AxisFlowWordRow

/-!
# Bounding the symmetric second difference at a contact

If the multiplicative gap is at most b, replacing the
product by the square of the arithmetic mean costs at
most the reciprocal slot count. The scale of the two
neighboring rows cancels from the product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem average_score {r k : ℝ} (hr : 0 < r) (hk : r ≤ k)
    (hb : 0 ≤ b) (ht : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : k*(1-u*v) ≤ b) :
    2*r*(1-(u+v)/2) ≤ b+1/r := by
  let a := (u+v)/2
  have ha : 0 ≤ a := by unfold a; positivity
  by_cases hh : 1 ≤ a
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*r)
      (sub_nonpos.mpr hh)).trans (by positivity)
  have hl : 0 ≤ 1-a := sub_nonneg.mpr (lt_of_not_ge hh).le
  have h₁ : 0 ≤ 1-a^2 := sub_nonneg.mpr (pow_le_one₀ ha (lt_of_not_ge hh).le)
  have h₂ : u*v ≤ a^2 := by unfold a; linarith only [sq_nonneg (u-v)]
  have hs : r*(1-a^2) ≤ b :=
    (mul_le_mul_of_nonneg_right hk h₁).trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1) (hr.le.trans hk)).trans hc)
  have he : r*(1-a) ≤ 1 := by
    apply le_trans _ (hs.trans ht)
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [mul_nonneg ha hl]
  have hd : 1-a ≤ 1/r := by rw [le_div_iff₀ hr,mul_comm]; exact he
  have hf := mul_le_mul he hd hl zero_le_one
  change 2*r*(1-a) ≤ b+1/r
  linarith only [hs,hf]

theorem slot_loss (hk : 1000000000000000000 ≤ c.k) :
    1/(slotsAt c:ℝ) < 1/10^12 := by
  have h : (1000000000000000000:ℝ) ≤ slotsAt c := by
    exact_mod_cast hk.trans (slot_range c).1
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith only [h])

end Patterns.Weighted.AxisFlow
