import Patterns.AxisFlowBroadCross

/-!
# Approximation of the normalized second difference

The comparison value is the height times u² minus
the original threshold and its rational slack. Keep
the factor H + 1 to include small heights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_kernel (hr : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ d) (hl : d ≤ 1/20)
    (hh : 0 ≤ H) (hb : 0 ≤ b) (hw : b ≤ 2) (hy : |y| ≤ 2*d)
    (he : R*v=u^2) (hs : R*y^2=H*u^2)
    (ha : ‖A-1‖ ≤ 2*v/3) (hn : ‖A-1‖ ≤ 3/2*d^2) (hc : ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v) :
    let X := broadKernel R b y A-↑(H*u^2-b:ℝ)
    ‖X‖ ≤ (H+1)*(1+3*u^2)*d ∧ |X.re| ≤ (H+1)*(3+14*u^2)*d^2 := by
  have hm : R*‖A-1‖ ≤ 2*u^2/3 := by linarith only [he,mul_le_mul_of_nonneg_left ha hr]
  have hf := broad_change_small hr hb hw hy hs hn hm
  obtain ⟨h₁,h₂⟩ := broad_mixed hr hv hd he hy ha hc
  dsimp only
  rw [← hs,broad_change]
  exact broad_kernel_scalar hh hd hl hf h₁ h₂

theorem BroadWindow.height (h : BroadWindow c z x b m) : 0 ≤ Density.profile c.p x z := by
  linarith only [h.data.floor,h.data.separation]

theorem BroadWindow.kernel (h : BroadWindow c z x b m) (hu : 0 ≤ u)
    (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    let t := u/waveSD c z x
    let d := (m:ℝ)*t
    let H := Density.profile c.p x z
    let X := broadKernel (slotsAt c) (b+1/10^12) (AxisPressure.speed c.p z x*t) A-↑(H*u^2-(b+1/10^12):ℝ)
    ‖X‖ ≤ (H+1)*(1+3*u^2)*d ∧ |X.re| ≤ (H+1)*(3+14*u^2)*d^2 := by
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  have hd := mul_nonneg (Nat.cast_nonneg m) ht
  obtain ⟨ha,hn⟩ := h.distance ht hl hq
  have hc := (h.root ht hl hq).1
  rw [h.data.standard] at ha hc
  exact broad_kernel (slots_pos c).le (by positivity) hd hl h.height
    (by linarith only [h.data.floor]) (by linarith only [h.data.ceiling])
    (h.turn_bound ht) (mul_div_cancel₀ _ (slots_pos c).ne') (h.data.profile_angle u) ha hn hc

theorem broad_factor (c : Center) (z x b t : ℝ) (A B : ℂ) :
    pulseBranch c z x b t A B =
      broadEnvelope c z x t A B*broadKernel (slotsAt c) b (AxisPressure.speed c.p z x*t) A := by
  rw [pulseBranch,tiny_amp_eq,broadEnvelope,broadKernel,frameClock,neg_mul]
  ring

end Patterns.Weighted.AxisFlow
