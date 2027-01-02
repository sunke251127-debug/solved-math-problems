import Patterns.AxisFlowCrossingLength

/-!
# An upper bound on the original word length

The orientation may remove at most one unit of length,
and the number of slots exceeds the score by at most one.
The conclusion is stated for the original, untrimmed word.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem deep_size (hc : c.p ≤ 54) (hl : ¬DeepWord c) :
    c.n ≤ 162*c.k+378 := by
  have hn : c.n ≤ usable c+1 := by
    unfold usable offset
    split <;> omega
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hw := Nat.mul_le_mul_left (3*slotsAt c+4) (by omega : max c.p 4 ≤ 54)
  unfold DeepWord at hl
  omega

def boundedEntry (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  compactEntry P K c z ∧ ¬DeepWord c ∧ c.n ≤ 162*c.k+378 ∧ c.n < 163*c.k

theorem bounded_entry (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hc : c.p ≤ 54) (h : compactEntry P K c z) : boundedEntry P K c z := by
  have hK : 1 ≤ K := by omega
  have hs := h.1.2.2.1.1
  have hu := hk.trans hs.2
  have h₀ : ¬DeepWord c := fun hl =>
    h.1.2.2.1.2.2.le.not_gt (deep_compact_long hp hK hs hu hl
      (h.1.arithmetic hp hK).2.le h.2.1.le)
  have hh := deep_size hc h₀
  exact ⟨h,h₀,hh,by omega⟩

theorem bounded_entry_needed (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ)) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ c.n < 163*c.k ∧
      ∃ z, 1 < z ∧ 0 < firstCoeff P (firstOddAtLeast K) z ∧ boundedEntry P K c z := by
  obtain ⟨c,hs,hc,z,hz,ha,ht⟩ := compact_entry_needed hp hk hl hn
  have hv := bounded_entry hp hk hc ht
  exact ⟨c,hs,hc,hv.2.2.2,z,hz,ha,hv⟩

end Patterns.Weighted.AxisFlow
