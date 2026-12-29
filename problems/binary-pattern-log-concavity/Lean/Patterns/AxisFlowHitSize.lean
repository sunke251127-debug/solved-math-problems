import Patterns.AxisFlowHitScale

/-!
# From finite-order to ordinary ultra-log-concavity

If the larger hit count exceeds the order, the
left side vanishes. Otherwise both remaining
sizes are positive and the larger one cancels.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

theorem HitULC.poisson (h : HitULC r f) (hf : ∀ i, 0 ≤ f i)
    (ht : ∀ i, r < i → f i=0) : Precedes (hitMark f) (prior f) := by
  intro i j hij
  have hn (a b : ℕ) : 0 ≤ hitMark f a*prior f b :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg a) (hf a)) (prior_nn hf b)
  rcases le_or_gt j r with hj|hj
  · have hh := h i j hij
    rw [hit_rest_prior,hit_rest_prior] at hh
    have hl : (r:ℝ)+1-j ≤ (r:ℝ)+1-i :=
      sub_le_sub_left (Nat.cast_le.mpr hij) _
    have hs : 0 < (r:ℝ)+1-i := by
      linarith only [show (i:ℝ) ≤ r from Nat.cast_le.mpr (hij.trans hj)]
    apply le_of_mul_le_mul_left _ hs
    linarith only [hh,mul_le_mul_of_nonneg_right hl (hn i j)]
  rw [hitMark,ht j hj,mul_zero,zero_mul]
  exact hn i j

theorem hit_price (h : Precedes (hitMark f) (prior f)) (hi : j < i) :
    ((i:ℝ)-j)^2/i*(prior f i*f j) ≤ hitCross (prior f) f i j := by
  have hh := h j i hi.le
  unfold hitMark at hh
  have hp : 0 < i := by omega
  have hl : (j:ℝ) ≤ i := Nat.cast_le.mpr hi.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),hitCross]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hl)]

end Patterns.Weighted.AxisFlow
