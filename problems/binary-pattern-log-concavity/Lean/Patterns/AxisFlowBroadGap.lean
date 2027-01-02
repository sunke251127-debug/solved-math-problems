import Patterns.AxisFlowBroadBoundary

/-!
# Perturbing the difference of the roots

The gap at zero is greater than one. Its reciprocal
can be controlled by a linear term and a mixed
quadratic remainder.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_gap (hd : 0 ≤ d) (hl : d ≤ 1/20) (ha : ‖A-1‖ ≤ 3/2*d^2)
    (hb : ‖B+(q:ℂ)‖ ≤ d) (hc : |(B+(q:ℂ)).re| ≤ 3*d^2) :
    ‖A-B-↑(1+q:ℝ)‖ ≤ 11/10*d ∧ |(A-B-↑(1+q:ℝ)).re| ≤ 9/2*d^2 := by
  rw [show A-B-↑(1+q:ℝ)=(A-1)-(B+(q:ℂ)) by push_cast; ring]
  constructor
  · apply (norm_sub_le _ _).trans
    linarith only [ha,hb,hd,mul_le_mul_of_nonneg_right hl hd]
  rw [Complex.sub_re]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  linarith only [(Complex.abs_re_le_norm _).trans ha,hc]

theorem broad_inverse (hg : 1 ≤ g) (hd : 0 ≤ d) (hl : d ≤ 1/20)
    (ha : ‖X-(g:ℂ)‖ ≤ 11/10*d) (hb : |(X-(g:ℂ)).re| ≤ 9/2*d^2) :
    BroadNear ((g:ℂ)/X) (2*d) (7*d^2) := by
  have hp := zero_le_one.trans hg
  have hh := norm_sub_norm_le (g:ℂ) X
  rw [Complex.norm_of_nonneg hp,norm_sub_rev] at hh
  have hs : 9/10 ≤ ‖X‖ := by linarith only [ha,hh,hl,hg]
  have hn : 0 < ‖X‖ := by linarith only [hs]
  have hv := norm_pos_iff.mp hn
  have hc : ‖(g:ℂ)/X-1‖ ≤ 2*d := by
    rw [div_sub_one hv,norm_div,div_le_iff₀ hn,norm_sub_rev]
    linarith only [ha,mul_le_mul_of_nonneg_left hs hd,hd]
  refine ⟨hc,?_⟩
  have he : (g:ℂ)*((g:ℂ)/X-1) =
      -((X-(g:ℂ))+(X-(g:ℂ))*((g:ℂ)/X-1)) := by
    field_simp <;> ring
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hg)
  conv_lhs => lhs; rw [← abs_of_nonneg hp]
  rw [← abs_mul,← Complex.re_ofReal_mul,he,Complex.neg_re,abs_neg,Complex.add_re]
  apply (abs_add_le _ _).trans
  apply (add_le_add le_rfl (Complex.abs_re_le_norm _)).trans
  rw [norm_mul]
  linarith only [hb,mul_le_mul ha hc (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right hg (sq_nonneg d),sq_nonneg d]

end Patterns.Weighted.AxisFlow
