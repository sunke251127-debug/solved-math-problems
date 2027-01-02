import Patterns.AxisFlowPivotSingleBudget

/-!
# The finite slot factor in the hit comparison

Keeping the unmarked slots in ultra log-concavity improves the
coefficient of the previous-hit term. The comparison remains true when
one or both of the middle coefficients vanish.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitULC.enlarge (hf : HitULC r f) (hr : r ≤ w)
    (hn : ∀ i, 0 ≤ f i) (ht : ∀ i, r < i → f i=0) : HitULC w f := by
  intro i j hij
  have he := hf i j hij
  have hh := hf.poisson hn ht i j hij
  have hw : (r:ℝ) ≤ w := by exact_mod_cast hr
  rw [hit_rest_prior,hit_rest_prior] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hw)]

theorem HitULC.slot_price (hf : HitULC r f) (hr : r ≤ k+1)
    (hn : ∀ i, 0 ≤ f i) (ht : ∀ i, r < i → f i=0) (hi : j < i) :
    slotSlope k j*(((i:ℝ)-j)^2/i*(prior f i*f j)) ≤ (1/3)*hitCross (prior f) f i j := by
  by_cases hj : j ≤ k+1
  · have hh := hf.enlarge hr hn ht j i hi.le
    rw [hit_rest_prior,hit_rest_prior,hitMark,hitMark,Nat.cast_add,Nat.cast_one] at hh
    have hx : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
    have hy : 0 < (k:ℝ)+2-j := by linarith
    have hd : (j:ℝ) ≤ i := by exact_mod_cast hi.le
    have hp : 0 < i := by omega
    rw [slotSlope,hitCross]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hd)]
  rw [hitCross,ht j (by omega),ht i (by omega)]
  simp

theorem hit_slot_nn (hf : HitULC r f) (hn : ∀ i, 0 ≤ f i)
    (ht : ∀ i, r < i → f i=0) (hi : j < i) :
    0 ≤ hitCross (prior f) f i j := by
  apply le_trans _ (hit_price (hf.poisson hn ht) hi)
  exact mul_nonneg (by positivity) (mul_nonneg (prior_nn hn i) (hn j))

end Patterns.Weighted.AxisFlow
