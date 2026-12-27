import Patterns.AxisFlowBellShift

/-!
# Controlling the first standardized difference

Use the linear phase of the mean and keep
the centered term quadratic. The error grows
linearly with the standardized mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_tangent (A : ℂ) (v : ℝ) :
    ‖A*phaseUnit v-1-Complex.I*v‖ ≤ ‖A-1‖+v^2/2 := by
  have hh := norm_add_le ((A-1)*phaseUnit v) (phaseUnit v-1-Complex.I*v)
  rw [show (A-1)*phaseUnit v+(phaseUnit v-1-Complex.I*v) =
    A*phaseUnit v-1-Complex.I*v by ring,norm_mul,phase_norm_one,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (phase_quad _))

theorem bell_neighbor (hl : 0 < l) (hx : 0 ≤ x) (hm : x ≤ 1/100)
    (hu : 0 ≤ u) (hb : 0 ≤ g) (hv : 0 ≤ v) (hw : v ≤ x) (he : l*v=g*u)
    (hp : ‖A‖ ≤ 1) (ha : ‖A-1‖ ≤ x) (hd : l*‖A-1‖ ≤ 4/3*x*u) :
    let Y := A*phaseUnit v
    ‖Y‖ ≤ 1 ∧ ‖Y-1‖ ≤ 2*x ∧ ‖bellDiff l Y‖ ≤ (1+g)*u ∧
      ‖bellDiff l Y-Complex.I*↑(g*u)‖ ≤ 2*(1+g)*x*u := by
  have hh := focus_unit A v
  rw [abs_of_nonneg hv] at hh
  dsimp only
  refine ⟨by rwa [norm_mul,phase_norm_one,mul_one],by linarith only [hh,ha,hw],?_,?_⟩
  · rw [bellDiff,norm_mul,Complex.norm_of_nonneg hl.le]
    linarith only [mul_le_mul_of_nonneg_left hh hl.le,hd,he,hu,mul_le_mul_of_nonneg_right hm hu]
  rw [← he,show bellDiff l (A*phaseUnit v)-Complex.I*↑(l*v) =
    (l:ℂ)*(A*phaseUnit v-1-Complex.I*v) by rw [bellDiff,Complex.ofReal_mul]; ring,
    norm_mul,Complex.norm_of_nonneg hl.le]
  apply (mul_le_mul_of_nonneg_left (bell_tangent _ _) hl.le).trans
  have hr : l*v^2 ≤ g*u*x := by
    rw [← he,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg hl.le hv)
  linarith only [hr,hd,mul_nonneg hx hu,show 0 ≤ g*u*x by positivity]

end Patterns.Weighted.AxisFlow
