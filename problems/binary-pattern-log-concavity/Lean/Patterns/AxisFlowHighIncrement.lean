import Patterns.AxisFlowHighExponential

/-!
# The increase of the loss under the corrected width

For a monomer count at most 1.33 times the width,
the quadratic gain from the binomial estimate
pays for most of the exponential remainder.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_increment (hu : 0 ≤ u) (ht : 0 ≤ t) (hv : t ≤ 1/3)
    (hs : u ≤ 133/100*t) (hx : 0 ≤ x) (he : x ≤ u*(1-17/40*t)) :
    Real.exp x ≤ 1+u*(1+19/50*t) := by
  have hh : x ≤ u := by linarith only [he,mul_nonneg hu ht]
  apply (high_exp hx (by linarith only [hh,hs,hv])).trans
  linarith only [he,pow_le_pow_left₀ hx hh 2,mul_le_mul_of_nonneg_left hs hu,mul_nonneg hu ht]

theorem HighRange.cover (h : HighRange p n r s) :
    (p:ℝ) ≤ highWidth p n s*Real.exp (highTilt (highDebit p n s)) := by
  rw [highWidth,mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg p) (high_cover h.debit.1 h.debit.2)

theorem HighRange.increment (h : HighRange p n r s) (hm : 0 ≤ μ) (hu : μ ≤ 133/100*p) :
    Real.exp (2*highTilt (highDebit p n s)*μ) ≤
      1+μ*((s:ℝ)/n)*(1+19/50*loadFactor p n s) := by
  have hs : 0 ≤ (s:ℝ)/n := by positivity
  have he : (p:ℝ)*((s:ℝ)/n)=loadFactor p n s := by unfold loadFactor; ring
  have hb : 18*((s:ℝ)/n) ≤ loadFactor p n s :=
    (mul_le_mul_of_nonneg_right h.width_real hs).trans_eq he
  have hh : highDebit p n s=(s:ℝ)/n/2*(1-11/25*loadFactor p n s) := by
    unfold highDebit
    ring
  have ht := high_tilt h.debit.1 hs h.load.1.le hb hh
  apply high_increment (mul_nonneg hm hs) h.load.1.le h.load.2
  · linarith only [mul_le_mul_of_nonneg_right hu hs,he]
  · have := h.debit.1
    unfold highTilt
    positivity
  linarith only [mul_le_mul_of_nonneg_right ht hm]

end Patterns.Weighted.AxisFlow
