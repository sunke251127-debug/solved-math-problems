import Patterns.FixedRateShape
import Patterns.RatioLeading

/-!
# Retaining the score in the denominator

Dropping a nonnegative boundary term can only increase the ratio.
The constraints k≤2m+1 and s≤k+1 then give the factor k+2.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Ratio

variable {p m k s : ℕ} {b : ℝ}

theorem index_le (hk : k ≤ 2*m+1) (hs : s ≤ k+1) :
    ((k:ℝ)+1)*s*(k+2) ≤ 4*((m:ℝ)+1)^2*(s+1) := by
  have he : (k:ℝ)+1 ≤ 2*((m:ℝ)+1) := by
    have ha : (k:ℝ) ≤ 2*m+1 := by exact_mod_cast hk
    linarith
  have hd : (s:ℝ) ≤ k+1 := by exact_mod_cast hs
  calc
    _ ≤ ((k:ℝ)+1)*((k:ℝ)+1)*(s+1) := by
      linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (k:ℝ)+1 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_pow_left₀ (by positivity) he 2]) (by positivity)

theorem rescale {v : ℝ} (hv : 0 ≤ v) (hk : k ≤ 2*m+1) (hs : s ≤ k+1) :
    ((k:ℝ)+1)*s/(4*((m:ℝ)+1)^2) * (v/(s+1)) ≤ v/(k+2) := by
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (index_le hk hs) hv]

theorem leading_shape (hp : 1 ≤ p) (hk : k ≤ 2*m+1) (hs : s ≤ k+1)
    (hl : 1 ≤ s) (d : ℕ) (hb : 0 ≤ b) :
    ((k:ℝ)+1)*((d+p+s+1).choose (s-1):ℝ)*((d+s+1).choose (s+1):ℝ) /
      (middle d p s m b)^2 <
        shape p (step ((d:ℝ)+1+p) (s+1))/(k+2) := by
  have he := shifted d hp (show 1 ≤ s+1 by omega)
  rw [Nat.cast_succ] at he
  have hr := one_lt_step (show 0 < (d:ℝ)+1+p by positivity) (show 0 < (s:ℝ)+1 by positivity)
  have hl' : 0 < (s:ℝ) := by exact_mod_cast hl
  have hh := (mul_lt_mul_of_pos_left he (show 0 < ((k:ℝ)+1)*s/(4*((m:ℝ)+1)^2)
    by positivity)).trans_le (rescale (shape_pos hr hp).le hk hs)
  rw [← coefficient d k m hp hl] at hh
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (sq_pos_of_pos (middle_pos d _ _ hp (le_refl 0))) ?_) hh
  exact pow_le_pow_left₀ (middle_pos d _ _ hp le_rfl).le (add_le_add le_rfl hb) _

end Patterns.Weighted.FixedRate
