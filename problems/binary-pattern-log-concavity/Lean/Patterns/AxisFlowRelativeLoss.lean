import Patterns.SlopeLoss

/-!
# Relative change of the odd loss at unrestricted activity

The error in the asymptotic line is increasing and less
than the square of the half-index. This makes one plus
the odd loss, divided by the activity, nonincreasing.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {l i M m r j : ℕ} {x y u : ℝ}

theorem stretch_odd (l : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) :
    x*(1+loss (2*l+1) y) ≤ y*(1+loss (2*l+1) x) := by
  have hm := Slope.error_mono hx hy l
  have hb := Slope.error_le hx l
  have hu : 0 ≤ ((l:ℝ)+1)^2 - Slope.error l x := by
    linarith only [hb,sq_nonneg (l:ℝ),Nat.cast_nonneg (α:=ℝ) l]
  have he := mul_nonneg (sub_nonneg.mpr hy) hu
  have hh := mul_le_mul_of_nonneg_left hm hx
  unfold Slope.error at he hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((l:ℝ)+1)^2 by positivity)
  linarith only [he,hh]

theorem stretch (ho : r%2=1) (hx : 0 ≤ x) (hu : 0 < u) (hw : u ≤ 1) :
    u^2*(1+loss r (x/u^2)) ≤ 1+loss r x := by
  obtain ⟨l,rfl⟩ : ∃ l, r=2*l+1 := ⟨r/2,by omega⟩
  have hv : u^2 ≤ 1 := pow_le_one₀ hu.le hw
  rcases hx.eq_or_lt with ht|ht
  · simpa [← ht,loss] using hv
  have hy : x ≤ x/u^2 := (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hx hv)
  have he := stretch_odd l hx hy
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [he]

end Patterns.Weighted.AxisFlow
