import Patterns.AxisFlowAngleShare

/-!
# Separating the second root without an angular restriction

The product bound is strong where the first root
is close to one. Elsewhere the angular contraction
takes over. The two estimates give uniform loss on
the entire second branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_secondary (ha : ‖A-1‖ ≤ 2*v/3) (hb : ‖B‖ ≤ 1-v/12)
    (hv : 0 ≤ v) (hh : ‖A*B‖ ≤ 1-e) : ‖B‖ ≤ 1-e/9 := by
  have hl : ‖B‖ ≤ 1 := by linarith only [hb,hv]
  have hy := norm_add_le (A*B) (B-A*B)
  rw [show A*B+(B-A*B)=B by ring] at hy
  have he : ‖B-A*B‖ ≤ 2*v/3 := by
    rw [norm_sub_rev,show A*B-B=(A-1)*B by ring,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans ha
  linarith only [hb,hh,he,hy]

theorem PhasePair.secondary (h : PhasePair p x (Density.share p x z) t A B)
    (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 1 < z) (ht : z ≤ 1187800) (hv : |t| ≤ π) :
    ‖B‖ ≤ 1-Density.share p x z/9 ∧ pulseGain p x z/2 ≤ ‖A-B‖ := by
  have hh : x < 1 := by linarith only [hu]
  have hz' := zero_lt_one.trans hz
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh hz'
  have hg := Density.spread_pos hp hx hh he hf
  have hw' := (wave_ratio_range he hf).1
  have h₀ := (angle_spread_share hp hw hx hu hz ht).2
  have hm := mul_le_mul (angle_pi hv) h₀ hg.le (by norm_num)
  obtain ⟨ha,_,hd⟩ := h.distance hp hx hh he hf (by linarith only [hm,hw'])
  have hb := (h.tiny hp hw hx hu hz' ht hv).2
  have hl := phase_constant_le hx hh he hf p t
  rw [h.const,norm_neg] at hl
  exact ⟨angle_secondary ha hb (by positivity)
    (hl.trans (div_le_self (sub_nonneg.mpr hf.le) (by linarith only [he]))),hd⟩

end Patterns.Weighted.AxisFlow
