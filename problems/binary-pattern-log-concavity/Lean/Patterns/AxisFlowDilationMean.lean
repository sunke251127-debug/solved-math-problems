import Patterns.AxisFlowDilationBounds
import Patterns.AxisFlowDilationWord

/-!
# The two reserves in terms of the mean number of hits

The backward comparison uses the expected room after
the double steps. The forward comparison uses the
expected slack at the next length. Both are nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def balanceAt (c : Center) (z : ℝ) (i : ℕ) :=
  available c c.n - c.p*mean c i z

def spaceAt (c : Center) (z : ℝ) (i : ℕ) :=
  available c c.n+1-required c i-((c.p:ℝ)-2)*mean c i z

theorem marked_mean (hz : 0 < z) (hi : 0 < c.row z i) :
    z*atLength marked c c.n i z = mean c i z*c.row z i := by
  rw [derivative_eq _ _ hz,mul_div_cancel₀ _ hz.ne',mean,div_mul_cancel₀ _ hi.ne']

theorem reserve_mean (hz : 0 < z) (hi : 0 < c.row z i) :
    (i:ℝ)+degreeShift c ≤ balanceAt c z i ∧ 0 ≤ spaceAt c z i := by
  have hh := paid_mix (Nat.cast_nonneg (α:=ℝ) (boundary c)) c.p c.n
    (i+degreeShift c) (i+rowShift c) (offset c) hz.le
  change ((c.p:ℝ)-2)*z*atLength marked c c.n i z ≤
    ((c.n:ℝ)-offset c-↑(i+degreeShift c:ℕ)-↑(i+rowShift c:ℕ)+1)*atLength main c c.n i z ∧
    c.p*z*atLength marked c c.n i z ≤
    ((c.n:ℝ)-offset c-↑(i+degreeShift c:ℕ))*atLength main c c.n i z at hh
  rw [original _ _ hz.le,mul_assoc _ z,marked_mean hz hi,mul_assoc _ z,marked_mean hz hi] at hh
  obtain ⟨h₁,h₂⟩ := hh
  unfold balanceAt spaceAt available required
  push_cast at h₁ h₂ ⊢
  constructor
  · apply le_of_mul_le_mul_right _ hi
    linarith only [h₂]
  apply le_of_mul_le_mul_right _ hi
  linarith only [h₁]

end Patterns.Weighted.AxisFlow
