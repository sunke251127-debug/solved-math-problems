import Patterns.AxisFlowSecondBound

/-!
# All three modes at a single separated root

Use the exact affine decomposition before taking
absolute values. The bound includes both immediate
neighbors and all four boundary conditions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def secondAmp (m : WaveMode) (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ)
    (X D A : ℂ) :=
  m.level d c z x X D A+((i:ℂ)-c.k)*m.step c x X D A

theorem second_rate (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ) (X D A : ℂ) :
    secondAmp .rate d c z x i X D A =
      waveCoeff (arcStep c.p X) D A (boundary c) (Density.root c.p z x) (waveEdge c z x)
        (waveJ c.p x X) (waveSignal d c z x i X) (i+rowShift c) := by
  rw [wave_coef_eq,waveCoefAt,secondAmp,WaveMode.level,WaveMode.step,← mul_assoc]

theorem SaddlePoint.second_amp (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (hi : i ≤ c.k+1) (hn : ‖X‖ = x)
    (ha : ‖A‖ ≤ Density.root c.p z x) (hd : Density.root c.p z x/2 ≤ ‖D‖) :
    waveDecay x X*‖secondAmp m d c z x i X D A‖ ≤
      100*((c.k:ℝ)+3)^2*(Density.root c.p z x+boundary c) := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hR := wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight
  obtain ⟨hw,hv⟩ := wave_decay hu hn
  have hv' := Nat.cast_nonneg (α:=ℝ) c.k
  have hb : ‖A+(boundary c:ℂ)‖ ≤ Density.root c.p z x+boundary c := by
    simpa only [Complex.norm_natCast] using (norm_add_le A (boundary c:ℂ)).trans
      (add_le_add ha le_rfl)
  cases m with
  | count =>
    rw [secondAmp,WaveMode.level,WaveMode.step,mul_zero,add_zero]
    exact mul_le_mul (by linarith only [hv,hv',sq_nonneg (c.k:ℝ)]) hb
      (norm_nonneg _) (by positivity)
  | move =>
    rw [secondAmp,WaveMode.level,WaveMode.step,mul_zero,add_zero,norm_mul,← mul_assoc]
    exact mul_le_mul ((h.move_bound hr d hn).trans
      (by linarith only [sq_nonneg ((c.k:ℝ)+3)])) hb (norm_nonneg _) (by positivity)
  | rate =>
    have hd' : 0 < ‖D‖ := by linarith only [hd,hR]
    rw [second_rate]
    apply second_bound (by linarith only [hv']) (by linarith only [(wave_order c hi).2.1])
      ha hw.le hv (h.signal_bound hr d hi hn) _ _ (h.edge_bound hr)
    · rw [norm_div,div_le_iff₀ hd']
      linarith only [hd,h.j_bound hr hn]
    rw [norm_div,div_le_iff₀ hd']
    linarith only [hd,wave_steps_norm c.p hu hn,wave_words_le (show 0 < c.p from c.hp) hx hu h.weight]

end Patterns.Weighted.AxisFlow
