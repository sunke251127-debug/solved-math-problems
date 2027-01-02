import Patterns.AxisFlowThinCoordinate

/-!
# A Gaussian approximation to the middle reading

Use the common height and the bound on the
distance of the neighbor factor from one. The
same polynomial dominates both coordinate errors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_mid_error (hx : 0 ≤ x) (hu : 0 ≤ bellHeight e) (hv : bellHeight e ≤ 1)
    (ha : ‖A-↑(bellHeight e*bellModel u)‖ ≤ (9*u^2+8)*x*bellWeight u)
    (hy : ‖Y‖ ≤ 1) (hh : ‖Y-1‖ ≤ 2*x) :
    ‖A*Y-↑(bellTarget (-1) 0 e u)‖ ≤ bellError u x 0 := by
  have hp := (bell_weight u).1
  have hw := hp.trans_le (bell_weight u).2
  have he := (mul_le_of_le_one_left hp.le hv).trans (bell_weight u).2
  have hd : A*Y-↑(bellTarget (-1) 0 e u) =
      (A-↑(bellHeight e*bellModel u))*Y+↑(bellHeight e*bellModel u)*(Y-1) := by
    simp only [bellTarget,zero_mul,sub_neg_eq_add,zero_add,mul_one]
    ring
  rw [hd]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (mul_nonneg hu hp.le)]
  unfold bellError bellPoly
  linarith only [(mul_le_of_le_one_right (norm_nonneg _) hy).trans ha,
    mul_le_mul he hh (norm_nonneg _) hw.le,
    show 0 ≤ u^4*x*bellWeight u by positivity,
    show 0 ≤ u^2*x*bellWeight u by positivity,mul_nonneg hx hw.le]

variable {h : SaddlePoint c z x}

theorem BellWindow.mid_error (b : BellWindow h t A B) (d : ArcSide) :
    let u := waveSD c z x*t
    ‖frameRead .mid .count d c z x t A B-↑(bellTarget (-1) 0 (Density.share c.p x z) u)‖ ≤
      bellError u ((c.p:ℝ)*t) 0 := by
  dsimp only
  rw [thin_middle_eq]
  exact thin_mid_error b.band (le_trans (by norm_num) h.height_range.1) h.height_range.2
    b.leading b.neighbor.1 b.neighbor.2.1

end Patterns.Weighted.AxisFlow
