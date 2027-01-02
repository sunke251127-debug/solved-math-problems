import Patterns.AxisFlowUlcNeighbor

/-!
# From a three-hit inequality to consecutive cross-products

Translate the natural-index weights i and m into the two rows
in the likelihood-ratio definition. The implication needs only
the outer right count to be positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_rest_nn (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, 0 < f i → i ≤ r) (i : ℕ) :
    0 ≤ prior (hitRest r f) i := by
  apply prior_nn _ i
  intro j
  rcases (hf j).eq_or_lt with he|he
  · rw [hitRest,← he,mul_zero]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hr j he))) he.le

theorem hit_prior_at (f : Coeffs) (hi : 1 ≤ i) :
    prior f i = f (i-1) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem hit_local_cross (hi : 1 ≤ i) (hu : i ≤ r)
    (hh : hitLocal i (r-i) (f (i-1)) (f i) (f (i+1))) :
    hitMark f (i+1)*prior (hitRest r f) i ≤ hitMark f i*prior (hitRest r f) (i+1) := by
  rw [hit_rest_prior,hit_rest_prior,hit_prior_at f hi,prior,hitMark,hitMark,Nat.cast_succ]
  rw [hitLocal,Nat.cast_sub hu] at hh
  linarith only [hh]

theorem hit_rest_pos (hr : ∀ i, 0 < f i → i ≤ r) (hI : IntervalRow f)
    (hi : 1 ≤ i) (hij : i ≤ j) (hl : 0 < prior (hitRest r f) i) (hh : 0 < f (j+1)) :
    0 < prior (hitRest r f) j := by
  rw [hit_rest_prior,hit_prior_at f hi] at hl
  rw [hit_rest_prior,hit_prior_at f (by omega : 1 ≤ j)]
  have hu := hr (j+1) hh
  have he : (j:ℝ) < r := by exact_mod_cast (show j < r by omega)
  have hy : (i:ℝ) ≤ r := by exact_mod_cast (show i ≤ r by omega)
  have hx := pos_of_mul_pos_right hl (by linarith only [hy])
  exact mul_pos (by linarith only [he]) (hI (by omega) (by omega) hx hh)

end Patterns.Weighted.AxisFlow
