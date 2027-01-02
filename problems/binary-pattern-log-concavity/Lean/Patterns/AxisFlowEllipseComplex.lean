import Patterns.AxisFlowEllipseLoss

/-!
# The rotated root inequality

Multiply by the conjugate of the root.
The estimate then uses only real polynomial
identities and no square root branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped ComplexConjugate

def ellipseLoss (e : ℝ) (Z : ℂ) :=
  e*(1-‖Z‖^2+(1-e^2)*Z.im^2)

theorem ellipse_norm (Y : ℂ) : ‖Y‖^2 = Y.re^2+Y.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

theorem ellipse_coordinate (h : Y^2=↑(1-q)*Z*Y+q) :
    (1-q)*‖Y‖^2*Z.re=(‖Y‖^2-q)*Y.re ∧
    (1-q)*‖Y‖^2*Z.im=(‖Y‖^2+q)*Y.im := by
  have hh := congrArg (fun y => y*conj Y) h
  change Y^2*conj Y=(↑(1-q)*Z*Y+q)*conj Y at hh
  rw [sq,add_mul,mul_assoc Y Y,mul_assoc (_*Z) Y,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hh
  have hr := congrArg Complex.re hh
  have hi := congrArg Complex.im hh
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im] at hr hi
  exact ⟨by linarith only [hr],by linarith only [hi]⟩

theorem ellipse_complex (he : 0 < e) (hf : e < 1) (hu : ‖Y‖ ≤ 1)
    (h : Y^2=↑(1-waveRatio e)*Z*Y+waveRatio e) : ellipseLoss e Z ≤ 1-‖Y‖^2 := by
  obtain ⟨ha,hb⟩ := ellipse_coordinate h
  have ht := ellipse_loss he hf (show ‖Y‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hu)
    (ellipse_norm Y) ha hb
  rw [ellipseLoss,ellipse_norm]
  linarith only [ht]

end Patterns.Weighted.AxisFlow
