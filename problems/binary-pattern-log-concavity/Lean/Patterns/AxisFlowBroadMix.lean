import Patterns.AxisFlowBroadFree

/-!
# The real part of the boundary average

The extra step count is at most three even at the
special end. Average the two estimates with the
actual boundary weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_convex (ha : 0 ≤ a) (hx : BroadNear X v w) (hy : BroadNear Y v w) :
    BroadNear ((X+(a:ℂ)*Y)/↑(1+a:ℝ)) v w := by
  have hh : 0 < 1+a := by positivity
  have hn : (↑(1+a:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  refine ⟨tiny_convex ha hx.1 hy.1,?_⟩
  rw [div_sub_one hn,show X+(a:ℂ)*Y-↑(1+a:ℝ) = (X-1)+(a:ℂ)*(Y-1) by push_cast; ring,
    Complex.div_ofReal_re,abs_div,abs_of_pos hh,div_le_iff₀ hh,Complex.add_re,Complex.re_ofReal_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [hx.2,mul_le_mul_of_nonneg_left hy.2 ha]

theorem broad_ends (hd : 0 ≤ d) (hl : d ≤ 1/20) (hn : n ≤ 2)
    (hf : BroadNear F d (d^2)) (hw : ‖F‖ ≤ 1) (ha : ‖A-1‖ ≤ 3/2*d^2)
    (hs : ‖A‖ ≤ 1) (ht : |t| ≤ 2*d) :
    BroadNear (F^n*A) (5*d) (14*d^2) ∧
      BroadNear (F^(n+1)*phaseUnit t) (5*d) (14*d^2) := by
  have hh := (BroadNear.norm_of_diff ha).weaken
    (show 3/2*d^2 ≤ 2*d by linarith only [hd,mul_le_mul_of_nonneg_right hl hd]) le_rfl
  constructor
  · apply ((hf.cube hd hw (by omega : n ≤ 3)).mul hh hs).weaken
    · exact le_of_eq (by ring)
    linarith only [sq_nonneg d]
  apply ((hf.cube hd hw (by omega : n+1 ≤ 3)).mul (broad_near_unit ht) (phase_norm_one t).le).weaken
    <;> exact le_of_eq (by ring)

end Patterns.Weighted.AxisFlow
