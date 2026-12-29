import Patterns.AxisFlowSecondPowers

/-!
# Pointwise bound at a neighboring score

An attenuation bound for one tilted root suffices.
No separate lower bound on its modulus is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def secondBound (c : Center) (z x q : ℝ) :=
  100*((c.k:ℝ)+3)^2*Density.root c.p z x*q^(c.k-2)

theorem second_indices (hk : 2 ≤ c.k) (hl : c.k-1 ≤ i) :
    1 ≤ i+rowShift c ∧ i+rowShift c ≤ i+degreeShift c+1 ∧ c.k-2+1 ≤ i+rowShift c := by
  cases hb : c.base <;> cases hs : c.start <;>
    simp [rowShift,degreeShift,hb,hs] <;> omega

theorem SaddlePoint.second_term (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (hl : c.k-1 ≤ i) (hi : i ≤ c.k+1) (hn : ‖X‖ = x)
    (ha : ‖A‖ ≤ Density.root c.p z x) (hd : Density.root c.p z x/2 ≤ ‖D‖)
    (hq : 0 ≤ q) (hv : q ≤ 1) (hm : waveDecay x X*‖A‖ ≤ q*Density.root c.p z x) :
    ‖m.term d c z x X D A i‖ ≤ secondBound c z x q*waveMass c z x i := by
  obtain ⟨hw,hw'⟩ := wave_decay h.center.1.2 hn
  have hk := hr.2.1
  obtain ⟨h₁,h₂,h₃⟩ := second_indices (by omega : 2 ≤ c.k) hl
  have he := second_trade_amp hw.le hw' (norm_nonneg _) ha hq hv hm h₁ h₂ h₃
    (h.second_amp hr d m hi hn ha hd) (by positivity)
    (wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight)
  change ‖arcFree (i+degreeShift c) (offset c) X*A^(i+rowShift c)*
    secondAmp m d c z x i X D A‖ ≤ _
  rw [norm_mul,norm_mul,norm_pow,wave_free_mod _ _ h.center.1.1 h.center.1.2 hn,
    secondBound,waveMass]
  linarith only [mul_le_mul_of_nonneg_left he
    (norm_nonneg (arcFree (i+degreeShift c) (offset c) (x:ℂ)))]

end Patterns.Weighted.AxisFlow
