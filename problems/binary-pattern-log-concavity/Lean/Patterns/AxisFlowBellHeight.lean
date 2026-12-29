import Patterns.AxisFlowBellLabels

/-!
# The height of the contribution of one root

Both the boundary and the normalization use
the real root. At zero angle the two factors
therefore cancel exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellHeight (e : ℝ) := 1/(1+waveRatio e)

theorem bell_height (he : 0 < e) (hf : e < 1) : bellHeight e=(1+e)/2 := by
  rw [bellHeight,div_eq_iff (by linarith only [(wave_ratio_range he hf).1] :
      1+waveRatio e ≠ 0),waveRatio]
  field_simp <;> ring

theorem SaddlePoint.height_range (h : SaddlePoint c z x) :
    1/2 ≤ bellHeight (Density.share c.p x z) ∧ bellHeight (Density.share c.p x z) ≤ 1 := by
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  rw [bell_height he hf]
  constructor <;> linarith only [he,hf]

theorem SaddlePoint.height_gap (h : SaddlePoint c z x) :
    bellHeight (Density.share c.p x z)*Density.gap c.p z x = Density.root c.p z x := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hp := (wave_ratio_range he hf).1
  rw [branch_gap_eq (show 0 < c.p from c.hp) hx hu h.weight,bellHeight,← mul_assoc,
    div_mul_cancel₀ _ (by positivity),one_mul]

theorem SaddlePoint.height_edge (h : SaddlePoint c z x) :
    Density.root c.p z x*frameEdge c z x = Density.root c.p z x+boundary c := by
  have hp := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  rw [frameEdge,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']

def bellFront (c : Center) (z x t : ℝ) (A B : ℂ) :=
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  (U+(boundary c:ℂ))/((U-V)*(frameEdge c z x:ℂ))

end Patterns.Weighted.AxisFlow
