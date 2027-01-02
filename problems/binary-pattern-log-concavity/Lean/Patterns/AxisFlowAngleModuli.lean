import Patterns.AxisFlowAngleCosine

/-!
# Comparing a root modulus with the positive root

The positive characteristic identity controls both
the sum and the difference of the two moduli. No
ordering of the roots is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_moduli (hl : 0 < L) (hm : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ L) (hv : b ≤ L) (he : L^2=M*L+a*b) :
    (a+b)^2*(M^2-(a-b)^2) ≤ (2*L-M)^2*(4*M*(L-a)) := by
  have hs : a+b ≤ 2*L-M := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have hh : 0 ≤ M-(a-b) := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hl.le hb)]
  have hq : M-(a-b) ≤ 2*(L-a) := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have hd : M^2-(a-b)^2 ≤ 4*M*(L-a) := by
    rw [sq_sub_sq]
    have hw : M+(a-b) ≤ 2*M := by linarith only [hh]
    linarith only [mul_le_mul hw hq hh (by positivity)]
  apply (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hu))

theorem angle_root_gap (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hs : arcStep p (arcPoint x t) = U+V)
    (hd : (z:ℂ)*arcPoint x t^p = -(U*V)) :
    x^2*(z*x^p)*angleCost p t ≤
      2*Density.gap p z x^2*Density.words p x*(Density.root p z x-‖U‖) := by
  have hm := Density.words_pos hp hx hu
  have hl := wave_root_pos hp hx hu hz
  have hh := wave_budget hp hx hu hz (arc_norm hx.le t)
  have h₁ := hh.root_bound hs hd
  have h₂ := hh.root_bound (hs.trans (add_comm U V)) (hd.trans (by rw [mul_comm U V]))
  have hn : z*x^p=‖U‖*‖V‖ := by
    have h := congrArg (fun y : ℂ => ‖y‖) hd
    simpa only [norm_neg,norm_mul,Complex.norm_of_nonneg hz.le,norm_pow,arc_norm hx.le] using h
  have he := Density.characteristic p hx hz
  rw [hn] at he
  have hb := angle_moduli hl hm (norm_nonneg _) (norm_nonneg _) h₁ h₂ (by linarith only [he])
  have hg : 2*Density.root p z x-Density.words p x=Density.gap p z x := by
    unfold Density.root
    ring
  rw [hg] at hb
  have hv := angle_majorize hs hd (wave_steps_norm p hu (arc_norm hx.le t))
  linarith only [hb,hv,angle_defect hp hx hu hz t]

end Patterns.Weighted.AxisFlow
