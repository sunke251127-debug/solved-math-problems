import Patterns.AxisFlowTinyDamping

/-!
# Approximating the leading power by the Gaussian

Telescope all r steps with the same exponential
majorant. Removing one step only costs a multiple
of the one-step variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_total (hr : 9 ≤ r) (hv : 0 ≤ v) (hu : v ≤ 1/10^14) (he : (r:ℝ)*v = u^2)
    (ht : 0 ≤ t) (hl : t ≤ 8/34)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ (t/2+1/1000000)*v) :
    ‖A‖^(r-1) ≤ bellWeight u ∧
      ‖A^r-(bellModel u:ℂ)‖ ≤ (t/2+1/10000)*u^2*bellWeight u := by
  obtain ⟨hm,hd⟩ := tiny_damping hv hu ha
  have hn : ‖A‖ ≤ Real.exp (-(3/8)*v) := by
    linarith only [hm,mul_le_mul_of_nonneg_right hl hv,hv,Real.add_one_le_exp (-(3/8)*v)]
  have hb : ‖(Real.exp (-(v/2)):ℂ)‖ ≤ Real.exp (-(3/8)*v) := by
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    linarith only [hv]
  have hf := tiny_damped_power hr hv he
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) hn _).trans hf,?_⟩
  have hp := bell_telescope (Real.exp_pos _).le hn hb hd (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),← Nat.cast_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ r),← Complex.ofReal_pow,← Real.exp_nat_mul,
    show (r:ℝ)* -(v/2) = -(u^2/2) by linarith only [he]] at hp
  apply hp.trans
  rw [show (r:ℝ)*((t/2+1/10000)*v) = (t/2+1/10000)*u^2 by rw [← he]; ring]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem tiny_power (hr : 10000 ≤ r) (hv : 0 ≤ v) (hu : v ≤ 1/10^14)
    (he : (r:ℝ)*v = u^2) (ht : 0 ≤ t) (hl : t ≤ 8/34) (hs : 34*t ≤ u)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ (t/2+1/1000000)*v) (hc : ‖A-1‖ ≤ 2*v/3) :
    ‖A^(r-1)‖ ≤ bellWeight u ∧
      ‖A^(r-1)-(bellModel u:ℂ)‖ ≤ (u/68+1/1000)*u^2*bellWeight u := by
  obtain ⟨hm,hh⟩ := tiny_total (by omega) hv hu he ht hl ha
  have h₁ : (10000:ℝ) ≤ r := by exact_mod_cast hr
  have hg : ‖1-A‖ ≤ u^2/10000 := by
    rw [norm_sub_rev]
    linarith only [hc,he,mul_le_mul_of_nonneg_right h₁ hv,hv]
  have hd := norm_add_le (A^(r-1)*(1-A)) (A^r-(bellModel u:ℂ))
  rw [show A^(r-1)*(1-A)+(A^r-(bellModel u:ℂ)) = A^(r-1)-(bellModel u:ℂ) by
        rw [mul_sub,mul_one,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
        ring,
      norm_mul,norm_pow] at hd
  have hw := (bell_weight u).1.trans_le (bell_weight u).2
  have hn := mul_nonneg (sq_nonneg u) hw.le
  refine ⟨by rw [norm_pow]; exact hm,?_⟩
  linarith only [hd,hh,mul_le_mul hm hg (norm_nonneg _) hw.le,
    mul_le_mul_of_nonneg_right hs hn,hn]

end Patterns.Weighted.AxisFlow
