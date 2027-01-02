import Patterns.AxisFlowSecondTerm

/-!
# Bounding a single root in all nine readings

Use one mass at the center of the three scores.
Each separate root contribution is controlled
before division by the difference of the roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.second_part (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (w : WavePart) (hn : ‖X‖ = x)
    (ha : ‖A‖ ≤ Density.root c.p z x) (hd : Density.root c.p z x/2 ≤ ‖D‖)
    (hq : 0 ≤ q) (hv : q ≤ 1) (hm : waveDecay x X*‖A‖ ≤ q*Density.root c.p z x) :
    ‖w.contribution m d c z x X D A‖ ≤
      2*((slotsAt c:ℝ)+1)*(secondBound c z x q*waveMass c z x c.k) := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hp : 0 < Density.base c.p z x := (h.panel d).scale_pos
  have hi := h.second_term hr d m (i:=c.k) (by omega) (by omega) hn ha hd hq hv hm
  have hl := h.second_term hr d m (i:=c.k-1) le_rfl (by omega) hn ha hd hq hv hm
  have ht := h.second_term hr d m (i:=c.k+1) (by omega) le_rfl hn ha hd hq hv hm
  unfold WaveMode.term at hi hl ht
  have he := wave_mass_next c z hx hu (c.k-1)
  rw [Nat.sub_add_cancel c.hk] at he
  rw [wave_mass_next c z hx hu c.k] at ht
  rw [← saddle_scale_sq c,WavePart.contribution,← w.at_term c hp,WavePart.combine]
  refine w.blend_bound (saddle_scale_pos c).le ?_ hi ?_
  · rw [norm_mul,Complex.norm_of_nonneg hp.le,he]
    linarith only [mul_le_mul_of_nonneg_left hl hp.le]
  rw [norm_div,Complex.norm_of_nonneg hp.le,div_le_iff₀ hp]
  linarith only [ht]

theorem second_fall (hk : 278 ≤ k) :
    10^16*400*((k:ℝ)+3)^3*(4/5)^(k-2) ≤ 1 := by
  have hl : (278:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 10^16*400*(4/5:ℝ) ≤ 10^12*76*((k:ℝ)+3)^2 := by
    linarith only [hl,sq_nonneg ((k:ℝ)-278)]
  rw [show k-2=k-3+1 by omega,pow_succ (4/5:ℝ) (k-3)]
  linarith only [wave_fifth hk,mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ((k:ℝ)+3)^3*(4/5)^(k-3) by positivity)]

end Patterns.Weighted.AxisFlow
