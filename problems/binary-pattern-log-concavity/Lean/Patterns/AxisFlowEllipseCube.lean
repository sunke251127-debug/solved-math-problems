import Mathlib.Analysis.Real.Pi.Bounds
import Patterns.AxisFlowEllipseUniform

/-!
# A sharper chord for small angles

The third order exponential remainder gives a rational
lower bound for the sine. A width-scaled angle at most
two retains at least five sixths of the chord length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem ellipse_sin_cube (ht : 0 ≤ t) : t-t^3/6 ≤ Real.sin t := by
  have hh : ‖phaseUnit t-1-Complex.I*t-(Complex.I*t)^2/2‖ ≤ t^3/6 := by
    have hr := phase_rest_bound (X:=Complex.I*t) (by simp) 3
    norm_num [phaseRest,phaseUnit,norm_mul,abs_of_nonneg ht,Nat.factorial] at hr ⊢
    exact hr
  have hi := (Complex.abs_im_le_norm _).trans hh
  have he : (phaseUnit t).im = Real.sin t := by
    rw [phaseUnit,mul_comm,Complex.exp_ofReal_mul_I_im]
  have hf : (Complex.I*t)^2/2=↑(-(t^2)/2:ℝ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast <;> ring
  rw [hf] at hi
  simp only [he,Complex.sub_im,Complex.ofReal_im,Complex.one_im,Complex.mul_im,
    Complex.I_im,Complex.I_re,Complex.ofReal_re,one_mul,zero_mul,zero_add,sub_zero] at hi
  linarith only [neg_le_abs ((Real.sin t-t)),hi]

theorem ellipse_chord_cube (hp : 0 < p) (ht : 0 ≤ t) :
    (1-((p:ℝ)*t)^2/24)*t ≤ ellipseChord p t := by
  apply le_of_mul_le_mul_right _ (half_pos (Nat.cast_pos.mpr hp : 0 < (p:ℝ)))
  rw [ellipse_chord_end hp]
  exact (show (1-((p:ℝ)*t)^2/24)*t*((p:ℝ)/2) =
    (p:ℝ)/2*t-((p:ℝ)/2*t)^3/6 by ring).trans_le (ellipse_sin_cube (by positivity))

theorem SaddlePoint.cubic_power (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (hq : 0 ≤ q) (hu : q ≤ 1-((c.p:ℝ)*|t|)^2/24)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    let E := 1+(q*(waveSD c z x*t))^2/278
    ‖A‖^(slotsAt c-1)*E^138 ≤ 1 ∧ ‖B‖^(slotsAt c-1)*E^138 ≤ 1 := by
  have ht : (c.p:ℝ)*|t| ≤ 2*π := by
    have hu' : (c.p:ℝ)*|t| ≤ 5 := by
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [hu,hq]
    linarith only [hu',Real.pi_gt_three]
  apply h.chord_power hk (sq_nonneg _) _ ht hh
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hv := Density.spread_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 he hf
  have hj := pow_le_pow_left₀ (mul_nonneg hq (abs_nonneg t))
    ((mul_le_mul_of_nonneg_right hu (abs_nonneg t)).trans (ellipse_chord_cube (show 0 < c.p from c.hp) (abs_nonneg t))) 2
  rw [mul_pow,sq_abs] at hj
  rw [mul_pow,mul_div_assoc,← h.standard,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj hv.le

end Patterns.Weighted.AxisFlow
