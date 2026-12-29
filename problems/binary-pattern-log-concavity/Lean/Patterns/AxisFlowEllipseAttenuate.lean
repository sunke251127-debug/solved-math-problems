import Patterns.AxisFlowEllipseRotate
import Patterns.AxisFlowSecondError

/-!
# A contraction for both roots on the whole circle

The ordinary-step variance and the variance due
to mixing are retained simultaneously. At a
repeated root the same inequality still holds.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem ellipse_root_norm (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (A : ℂ) :
    ‖ellipseRoot p x z t A‖ = ‖A‖/Density.root p z x := by
  rw [ellipseRoot,ellipseTurn,norm_mul,phase_norm_one,mul_one,norm_div,
    Complex.norm_of_nonneg (wave_root_pos hp hx hu hz).le]

theorem ellipse_native (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (A : ℂ) :
    ‖A‖ = waveCut x t*‖ellipseRoot p x z t (phaseNative p x z t A)‖ := by
  have hr := wave_root_pos hp hx hu hz
  rw [ellipse_root_norm hp hx hu hz,← mul_div_assoc,eq_div_iff hr.ne']
  exact (phase_attenuation hp hx hu hz t A).symm

theorem ellipse_physical (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hs : arcStep p (arcPoint x t) = A+B) (ht : (z:ℂ)*arcPoint x t^p = -(A*B)) :
    ellipseLoss (Density.share p x z) (ellipseStep p x t) ≤ 1-‖ellipseRoot p x z t A‖^2 := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have hr := wave_budget hp hx hu hz (arc_norm hx.le t)
  have hq : ‖ellipseRoot p x z t A‖ ≤ 1 := by
    rw [ellipse_root_norm hp hx hu hz,div_le_one hr.pos]
    exact hr.root_bound hs ht
  apply ellipse_complex he hf hq (ellipse_quadratic hp hx hu hz ?_)
  rw [hs,ht]
  ring

def ellipseCap (p : ℕ) (x e t : ℝ) :=
  waveCut x t^2*(1-ellipseLoss e (ellipseStep p x t))

theorem PhasePair.ellipse (h : PhasePair p x (Density.share p x z) t A B)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    ‖A‖^2 ≤ ellipseCap p x (Density.share p x z) t ∧
    ‖B‖^2 ≤ ellipseCap p x (Density.share p x z) t := by
  obtain ⟨hs,ht⟩ := h.physical hp hx hu hz
  have hh (U V : ℂ) (hl : arcStep p (arcPoint x t) =
      phaseNative p x z t U + phaseNative p x z t V)
      (hq : (z:ℂ)*arcPoint x t^p = -(phaseNative p x z t U*phaseNative p x z t V)) :
      ‖U‖^2 ≤ ellipseCap p x (Density.share p x z) t := by
    rw [ellipse_native hp hx hu hz t U,mul_pow,ellipseCap]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [ellipse_physical hp hx hu hz hl hq]
  exact ⟨hh A B hs ht,hh B A (by rw [add_comm]; exact hs)
    (by rw [mul_comm (phaseNative _ _ _ _ B)]; exact ht)⟩

end Patterns.Weighted.AxisFlow
