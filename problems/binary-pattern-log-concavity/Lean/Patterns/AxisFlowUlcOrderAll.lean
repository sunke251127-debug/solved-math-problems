import Patterns.AxisFlowUlcLocal

/-!
# From adjacent hit comparisons to every pair of indices

Transitivity is used only inside the positive support. At either
end a zero product closes the comparison directly, so no positivity
assumption on the sum of the row is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ulc_of_local (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, 0 < f i → i ≤ r) (hI : IntervalRow f)
    (ht : ∀ i, 1 ≤ i → 0 < f (i+1) → hitLocal i (r-i) (f (i-1)) (f i) (f (i+1))) :
    HitULC r f := by
  intro i j hij
  by_cases h0 : i=0
  · subst i
    simp [hitMark,prior]
  have hi : 1 ≤ i := by omega
  have hm (k : ℕ) : 0 ≤ hitMark f k := mul_nonneg (Nat.cast_nonneg k) (hf k)
  have hn := hit_rest_nn hf hr
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    rcases (hf (j+1)).eq_or_lt with he|he
    · rw [hitMark,← he,mul_zero,zero_mul]
      exact mul_nonneg (hm _) (hn _)
    rcases (hn i).eq_or_lt with hl|hl
    · rw [← hl,mul_zero]
      exact mul_nonneg (hm _) (hn _)
    have hu := hr _ he
    have hp := hit_rest_pos hr hI hi hij hl he
    have hh := hit_local_cross (by omega : 1 ≤ j) (by omega : j ≤ r) (ht j (by omega) he)
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right hh hl.le,
      mul_le_mul_of_nonneg_right ih (hn (j+1))]

theorem line_ulc (hp : 2 ≤ p) (hb : b ≤ 1) (hr : r ≤ s+1) (n : ℕ) :
    HitULC r (hitLine p b s n r) := by
  apply ulc_of_local (line_nn p b s n r)
  · intro i hi
    have he := ((line_support hp hb).mp hi).1
    omega
  · intro i j k _ hj _ hk
    exact line_down hp hb hk hj
  intro i hi hz
  have he := ((line_support hp hb).mp hz).1
  exact line_local hp hb (by omega) hr hi hz

end Patterns.Weighted.AxisFlow
