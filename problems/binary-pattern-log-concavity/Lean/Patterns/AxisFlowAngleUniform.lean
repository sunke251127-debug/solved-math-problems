import Patterns.AxisFlowAngleLarge

/-!
# An angular contraction in full variance units

The same constant works on the full semicircle
at every width in the compact range, provided
the saddle radius is at most one billionth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_contract (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) (hv : |t| ≤ π)
    (ha : a ≤ waveCut x t)
    (hb : a ≤ waveCut x t*(1-angleLoss p x (Density.share p x z) t)) :
    a ≤ 1-t^2*Density.spread p x (Density.share p x z)/12 := by
  have hh : x < 1 := by linarith only [hu]
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh hz
  have hl : x ≤ 1/1000 := by linarith only [hu]
  obtain ⟨h₁,h₂⟩ := angle_free hx hl hv
  have hd := mul_le_mul_of_nonneg_right (angle_spread hp hx hh hz) (sq_nonneg t)
  have hg := mul_nonneg (hx.le.trans (angle_geo_range hx hl).1) (sq_nonneg t)
  by_cases ho : p=1 ∨ p=3
  · have hy := angle_odd ho hx (by linarith only [hu]) he hf hv
    have hq : 0 ≤ angleExtra p x (Density.share p x z)*t^2 := by
      have hn : 0 ≤ 1-Density.share p x z^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
      unfold angleExtra
      positivity
    have hm := mul_le_mul h₁ hy (mul_nonneg (by norm_num) hq) (by linarith only [h₁])
    linarith only [hb,h₂,hd,hg,hq,hm]
  have hm : angleExtra p x (Density.share p x z) ≤ phaseVar x/10 := by
    rcases (by omega : p=2 ∨ 4 ≤ p) with h|h
    · subst p
      exact angle_two hx hl he hf
    exact angle_large h hw hx hu hz ht
  linarith only [ha,h₂,hd,hg,mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

theorem PhasePair.tiny (h : PhasePair p x (Density.share p x z) t A B)
    (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) (hv : |t| ≤ π) :
    ‖A‖ ≤ 1-t^2*Density.spread p x (Density.share p x z)/12 ∧
    ‖B‖ ≤ 1-t^2*Density.spread p x (Density.share p x z)/12 := by
  have hh : x < 1 := by linarith only [hu]
  obtain ⟨ha,hb⟩ := h.cut hp hx hh hz
  obtain ⟨hd,he⟩ := h.angle hp hx hh hz
  exact ⟨angle_contract hp hw hx hu hz ht hv ha hd,angle_contract hp hw hx hu hz ht hv hb he⟩

end Patterns.Weighted.AxisFlow
