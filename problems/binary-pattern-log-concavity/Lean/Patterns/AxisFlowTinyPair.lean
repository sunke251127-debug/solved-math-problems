import Patterns.AxisFlowTinyFree

/-!
# The two centered factors of a single step

Allow the second factor to be either a truncated
geometric law or a second copy of the full one.
The common estimate also covers a zero variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_variance (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    Density.variance p x ≤ phaseVar x := by
  unfold Density.variance phaseVar
  have hg := Density.geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le hu hp.ne')
  exact sub_le_self _ (by positivity)

theorem tiny_product (hx : 0 ≤ x) (ht : 0 ≤ t)
    (ha : ‖X-1+↑(x/2:ℝ)‖ ≤ 17/100*t*x) (hb : ‖Y-1+↑(y/2:ℝ)‖ ≤ 17/100*t*x)
    (hn : ‖Y‖ ≤ 1) (hl : ‖Y-1‖ ≤ t/50) :
    ‖X*Y-1+↑((x+y)/2:ℝ)‖ ≤ 7/20*t*x := by
  have he : X*Y-1+↑((x+y)/2:ℝ) =
      (X-1+↑(x/2:ℝ))*Y+(Y-1+↑(y/2:ℝ))-(↑(x/2:ℝ):ℂ)*(Y-1) := by
    push_cast
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ x/2)]
  linarith only [ha,hb,mul_le_of_le_one_right (norm_nonneg (X-1+↑(x/2:ℝ))) hn,
    mul_le_mul_of_nonneg_left hl hx]

theorem tiny_pair (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (ht : 0 ≤ t) (hl : t ≤ 1) (hy : y ≤ phaseVar x) (hc : PhaseControl Y t y)
    (hb : ‖Y-1+↑(t^2*y/2:ℝ)‖ ≤ 17/100*t*(t^2*phaseVar x)) :
    ‖phaseGeo x t*Y-1+↑(t^2*(phaseVar x+y)/2:ℝ)‖ ≤ 7/20*t*(t^2*phaseVar x) := by
  obtain ⟨h₁,h₂,_⟩ := angle_geo_range hx (by linarith only [hu])
  have hv := hx.trans_le h₁
  rw [mul_add]
  apply tiny_product (by positivity) ht (tiny_free hx hu ht) hb hc.1
  have hm : y ≤ 1/25 := by linarith only [hy,h₂,hu]
  linarith only [hc.2,mul_le_mul_of_nonneg_left hm (sq_nonneg t),
    mul_le_mul_of_nonneg_right hl ht]

end Patterns.Weighted.AxisFlow
