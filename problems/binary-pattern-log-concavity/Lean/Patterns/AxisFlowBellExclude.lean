import Patterns.AxisFlowBellLower
import Patterns.AxisFlowSaddleWitness

/-!
# Eliminating a full interval of candidate shares

For sufficiently large scores an exceptional
point must have a share below one quarter or
strictly above forty-one hundredths. The larger
share has an explicit pressure bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.bell_exclude (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (he : 1/4 ≤ Density.share c.p x z) :
    41/100 < Density.share c.p x z := by
  by_contra! ht
  linarith only [h.bell_low hr ht,h.bell_flat hr hk he]

theorem bell_wide {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧ h.exception ∧
      (Density.share c.p x z < 1/4 ∨
        (41/100 < Density.share c.p x z ∧ Density.profile c.p x z < 10073/10000 ∧
          (h.score < 944/1000 → Density.profile c.p x z < 9514/10000))) := by
  obtain ⟨c,hc,z,x,h,hr,hu⟩ := saddle_wide hp (by omega) hn
  refine ⟨c,hc,z,x,h,hr,hu,?_⟩
  rcases lt_or_ge (Density.share c.p x z) (1/4) with ht|ht
  · exact .inl ht
  have hs := hk.trans hc.2
  exact .inr ⟨h.bell_exclude hr hs ht,h.bell_flat hr hs ht,h.bell_after hr hs ht⟩

end Patterns.Weighted.AxisFlow
