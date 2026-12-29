import Patterns.AxisFlowEllipseEven

/-!
# The full variance controls the centered root powers

For the first half-turn of the dimer phase the
bound uses only the standardized angle and the
number of slots. It holds for both roots and
requires no separation between them.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem SaddlePoint.chord (h : SaddlePoint c z x)
    (hl : (c.p:ℝ)*|t| ≤ 2*π) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    let E := 1+ellipseChord c.p |t|^2*Density.spread c.p x (Density.share c.p x z)
    ‖A‖^2*E ≤ 1 ∧ ‖B‖^2*E ≤ 1 := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  obtain ⟨ha,hb⟩ := hh.ellipse (show 0 < c.p from c.hp) hx hu h.weight
  exact ⟨ellipse_modulus (show 0 < c.p from c.hp) hx hu he hf h.loss.le hl ha,
    ellipse_modulus (show 0 < c.p from c.hp) hx hu he hf h.loss.le hl hb⟩

theorem SaddlePoint.ellipse_decay (h : SaddlePoint c z x)
    (hl : (c.p:ℝ)*|t| ≤ π) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    let E := 1+(2/π)^2*(waveSD c z x*t)^2/(slotsAt c:ℝ)
    ‖A‖^2*E ≤ 1 ∧ ‖B‖^2*E ≤ 1 := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hv := Density.spread_pos (show 0 < c.p from c.hp) hx hu he hf
  have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 2/π*|t|)
    (ellipse_chord_lower (show 0 < c.p from c.hp) (abs_nonneg t) hl) 2
  rw [mul_pow,sq_abs] at hj
  have hs : 1+(2/π)^2*(waveSD c z x*t)^2/(slotsAt c:ℝ) ≤
      1+ellipseChord c.p |t|^2*Density.spread c.p x (Density.share c.p x z) := by
    rw [mul_div_assoc,← h.standard]
    linarith only [mul_le_mul_of_nonneg_right hj hv.le]
  obtain ⟨ha,hb⟩ := h.chord (by linarith only [hl,Real.pi_pos]) hh
  exact ⟨(mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ha,
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans hb⟩

end Patterns.Weighted.AxisFlow
