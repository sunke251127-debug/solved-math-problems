import Patterns.AxisFlowEllipseAttenuate

/-!
# A common chord bound on all subintervals

The endpoint is chosen at half the width.
The same chord applies to every pair of tile
lengths and to a unit geometric step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

def ellipseChord (p : ℕ) (t : ℝ) := Real.sin ((p:ℝ)/2*t)/((p:ℝ)/2)

theorem ellipse_chord_end (hp : 0 < p) (t : ℝ) :
    ellipseChord p t*((p:ℝ)/2)=Real.sin ((p:ℝ)/2*t) :=
  div_mul_cancel₀ _ (half_pos (Nat.cast_pos.mpr hp : 0 < (p:ℝ))).ne'

theorem ellipse_chord_nonneg (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    0 ≤ ellipseChord p t :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith only [hl]))
    (by positivity)

theorem ellipse_chord_lower (hp : 0 < p) (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ π) :
    2/π*t ≤ ellipseChord p t := by
  have hv : 0 < (p:ℝ)/2 := by positivity
  rw [ellipseChord,le_div_iff₀ hv]
  exact (show 2/π*t*((p:ℝ)/2) = 2/π*((p:ℝ)/2*t) by ring).trans_le
    (Real.mul_le_sin (by positivity) (by linarith only [hl]))

theorem ellipse_chord (hp : 0 < p) (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π)
    (hu : 0 ≤ u) (hv : u ≤ (p:ℝ)/2) :
    ellipseChord p t*u ≤ Real.sin (u*t) := by
  have hh : 0 < (p:ℝ)/2 := by positivity
  have hr := div_nonneg hu hh.le
  have hs := (div_le_one hh).mpr hv
  have hw : (p:ℝ)/2*t ∈ Set.Icc (0:ℝ) π := ⟨by positivity,by linarith only [hl]⟩
  have ha := Real.strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,Real.pi_pos.le⟩)
    hw (sub_nonneg.mpr hs) hr (sub_add_cancel _ _)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add] at ha
  rw [show u/((p:ℝ)/2)*((p:ℝ)/2*t)=u*t by field_simp] at ha
  rw [ellipseChord,show Real.sin ((p:ℝ)/2*t)/((p:ℝ)/2)*u =
    u/((p:ℝ)/2)*Real.sin ((p:ℝ)/2*t) by ring]
  exact ha

theorem ellipse_cosine (hp : 0 < p) (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π)
    (hu : |u| ≤ (p:ℝ)) :
    ellipseChord p t^2*u^2/2 ≤ 1-Real.cos (u*t) := by
  have hh := pow_le_pow_left₀
    (mul_nonneg (ellipse_chord_nonneg ht hl) (by positivity : 0 ≤ |u|/2))
    (ellipse_chord hp ht hl (by positivity) (by linarith only [hu] : |u|/2 ≤ (p:ℝ)/2)) 2
  rw [mul_pow,div_pow,sq_abs,Real.sin_sq_eq_half_sub,
    show 2*(|u|/2*t)=|u|*t by ring] at hh
  have he : Real.cos (|u|*t)=Real.cos (u*t) := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,Real.cos_neg]
  rw [he] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
