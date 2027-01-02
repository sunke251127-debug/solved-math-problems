import Patterns.AxisFlowCentralStrict
import Patterns.AxisFlowScreenRows

/-!
# Only short words at large actual widths and scores

Use the middle-band comparison and the long-row
argument on opposite sides of the same endpoint.
The stricter activity restriction for short words
now applies to the entire remaining range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {Z : ℝ} {P K p n k i j r s : ℕ} {c : Center} {x z e : ℝ}

def Below (c : Center) := 4*usable c < 3*(slotsAt c*c.p)

theorem Below.short (h : Below c) : ShortWord c := by
  obtain ⟨hr,hs,hu⟩ := slot_range c
  have ht := Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_right c.p (by omega : slotsAt c ≤ c.k+1))
  unfold ShortWord
  rw [Nat.mul_assoc]
  unfold Below at h
  exact h.le.trans ht

theorem above_screen (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : 3*(slotsAt c*c.p) ≤ 4*usable c)
    (h : Screen P K z) : reference P K z < c.gap z := by
  rcases le_total (usable c) ((3*slotsAt c+4)*c.p) with hu|hu
  · exact central_strict hP hK hc hp hk hl hu h.1.1
  exact long_screen hP hK hc hp hk hu h

theorem above_valid (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : 3*(slotsAt c*c.p) ≤ 4*usable c)
    (h : z ∈ valid P K) : reference P K z < c.gap z :=
  above_screen hP hK hc hp hk hl (valid_screen hP hK h)

theorem Tight.below (h : Tight P K z c) (hp : 1 ≤ P) (hk : 278 ≤ K)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) : Below c := by
  have hu : usable c ≤ (3*slotsAt c+4)*c.p := (lt_of_not_ge (h.not_long hp hk ha)).le
  unfold Below
  by_contra! hl
  have hw := h.1.1
  have ht := h.1.2.1
  rcases h.2 with ⟨hf,_⟩|⟨hf,_⟩
  · exact hf.2.2.1.2.2.le.not_gt (central_strict hp (by omega) hf.2.2.1.1 hw ht hl hu hf.1.1)
  exact hf.2.2.1.2.2.le.not_gt (central_strict hp (by omega) hf.2.2.1.1 hw ht hl hu hf.1.1)

theorem short_witness (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ z, 0 < firstCoeff P (firstOddAtLeast K) z ∧ ∃ c : Center,
      Tight P K z c ∧ Below c ∧ z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2) := by
  obtain ⟨z,hz,c,h⟩ := tight_wide hp hk hn
  have ht := h.below (by omega) hk hz.le
  exact ⟨z,hz,c,h,ht,h.1.2.2.2.2.1 ht.short⟩

end Patterns.Weighted.AxisFlow
