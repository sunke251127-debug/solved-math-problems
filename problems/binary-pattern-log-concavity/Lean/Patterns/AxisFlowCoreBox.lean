import Patterns.AxisFlowCoreRead

/-!
# A central box with two directional tests

Only the retained integrals enter the box.
The tests are polynomial in the nine entries
for fixed radius, weight and integer parameters.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g L : ℝ} {X : ℂ} {f F : ArcTriple}

def SaddlePoint.centralBox (h : SaddlePoint c z x) (d : ArcSide) (F : WaveMode → ArcTriple) :
    Prop :=
  ∀ (m : WaveMode) (w : WavePart), |w.read (F m)-h.slice d m w| ≤ 3/10^12

def CoreScope (c : Center) (z x : ℝ) : Prop :=
  55 ≤ c.p ∧ 278 ≤ c.k ∧ 2*c.k+c.p ≤ c.n+2 ∧ Below c ∧ AboveFloor c ∧
    z/(c.p:ℝ)^2 ≤ 85*((c.k:ℝ)+2)^2 ∧ 1 < ((c.k:ℝ)+2)^10*x^c.p

def coreValue (c : Center) (F : WaveMode → ArcTriple) :=
  arcScore c.k (saddleScale c) (F .count)

def coreSlope (d : ArcSide) (c : Center) (z x : ℝ) (F : WaveMode → ArcTriple) :=
  coreQuartic c.k (saddleScale c) (d.orient*slopeMove c.p x (Density.share c.p x z)/(c.p:ℝ)^2)
    (F .count) (F .move) (F .rate)

def coreThreat (d : ArcSide) (c : Center) (z x : ℝ) (F : WaveMode → ArcTriple) : Prop :=
  0 < (F .count).mid ∧
    coreValue c F ≤ (F .count).mid^2*reference c.p c.k z ∧
    ((d = .before ∧ z/(c.p:ℝ)^2 < 506 ∧ (F .count).mid^2*(966/1000) < coreValue c F ∧
      coreSlope d c z x F < (F .count).mid^4*(3/100)) ∨
     (d = .after ∧ coreValue c F < (F .count).mid^2*(944/1000) ∧
      (coreValue c F < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36) ∧
      (F .count).mid^4*(1/4) < coreSlope d c z x F))

theorem SaddlePoint.core_scope (h : SaddlePoint c z x) (hr : h.range) : CoreScope c z x :=
  ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,h.power hr⟩

theorem SaddlePoint.core_test (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide) :
    coreThreat d c z x (h.full d) ↔
      ((d = .before ∧ z/(c.p:ℝ)^2 < 506 ∧ 966/1000 < h.score ∧ h.signedBound d < 3/100) ∨
       (d = .after ∧ h.score < 944/1000 ∧
        (h.score < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36) ∧ 1/4 < h.signedBound d)) := by
  have ht := h.core_pos hr
  have hu := pow_pos ht 2
  have hv := pow_pos ht 4
  have hn : coreMass c z x^2*h.score < 0 ↔ h.score < 0 := by
    simpa only [mul_zero] using (show coreMass c z x^2*h.score < coreMass c z x^2*0 ↔
      h.score < 0 from mul_lt_mul_iff_right₀ hu)
  simp only [coreThreat,coreValue,coreSlope,h.core_count hr,h.core_score,h.core_slope hr,
    ht,true_and,mul_le_mul_iff_right₀ hu,hr.2.2.2.2.2.2,
    mul_lt_mul_iff_right₀ hu,mul_lt_mul_iff_right₀ hv,hn]

theorem SaddlePoint.core_exception (h : SaddlePoint c z x) (hr : h.range)
    (he : h.exception) :
    ∃ d F, h.centralBox d F ∧ coreThreat d c z x F := by
  rcases he with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact ⟨.before,h.full .before,h.core_error hr .before,
      (h.core_test hr .before).mpr (.inl ⟨rfl,ha,hb,hc⟩)⟩
  exact ⟨.after,h.full .after,h.core_error hr .after,
    (h.core_test hr .after).mpr (.inr ⟨rfl,ha,hb,hc⟩)⟩

end Patterns.Weighted.AxisFlow
