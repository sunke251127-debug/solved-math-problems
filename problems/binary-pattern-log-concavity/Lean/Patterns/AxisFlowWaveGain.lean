import Patterns.AxisFlowWaveJump

/-!
# A uniform pointwise bound on the rate wave

The order and slot counts may both vary by one
between adjacent scores. The bound covers them
simultaneously at the actual width and score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_order (c : Center) (hi : i ≤ c.k+1) :
    (↑(i+degreeShift c:ℕ):ℝ)+1 ≤ (c.k:ℝ)+3 ∧
    (↑(i+rowShift c:ℕ):ℝ)+1 ≤ (c.k:ℝ)+3 ∧ (slotsAt c:ℝ) ≤ (c.k:ℝ)+3 := by
  obtain ⟨ha,hb,hc⟩ := slot_range c
  unfold slotsAt orderAt at *
  exact_mod_cast (show i+degreeShift c+1 ≤ c.k+3 ∧ i+rowShift c+1 ≤ c.k+3 ∧
    c.k+rowShift c ≤ c.k+3 by omega)

theorem SaddlePoint.signal_bound (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (hi : i ≤ c.k+1) (hn : ‖X‖ = x) :
    waveDecay x X*‖waveSignal d c z x i X‖ ≤ 28*((c.k:ℝ)+3) := by
  obtain ⟨h₁,_,h₂⟩ := wave_order c hi
  obtain ⟨hw,hv⟩ := wave_decay h.center.1.2 hn
  unfold waveSignal
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw.le).trans
  rw [mul_add]
  have ha := (mul_le_of_le_one_left (norm_nonneg _) hv).trans (h.free_bound hr (i+degreeShift c) hn)
  linarith only [h₁,h₂,ha,h.shift_bound hr d hn]

theorem SaddlePoint.integrand_bound (h : SaddlePoint c z x) (hr : h.range)
    (d : ArcSide) (hi : i ≤ c.k+1) (hn : ‖X‖ = x) :
    waveDecay x X*‖waveIntegrand d c z x i X‖ ≤
      (38*((c.k:ℝ)+3))*waveCeiling (Density.root c.p z x) (boundary c) (i+rowShift c) := by
  obtain ⟨hw,hv⟩ := wave_decay h.center.1.2 hn
  have hb := wave_budget (p:=c.p) c.hp h.center.1.1 h.center.1.2 h.weight hn
  apply (hb.body_bound (boundary c) (i+rowShift c) (h.edge_bound hr)
    (h.j_bound hr hn) hw.le hv (h.signal_bound hr d hi hn)).trans
  apply mul_le_mul_of_nonneg_right _ (wave_ceiling_pos hb.pos _ _).le
  linarith only [(wave_order c hi).2.1,Nat.cast_nonneg (α:=ℝ) c.k]

end Patterns.Weighted.AxisFlow
