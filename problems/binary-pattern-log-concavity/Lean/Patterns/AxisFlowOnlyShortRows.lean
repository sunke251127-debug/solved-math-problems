import Patterns.AxisFlowOnlyShort
import Patterns.AxisFlowShortLog

/-!
# An equivalent short-length test of the universal conjecture

The new length floor applies already at score two.
Above the high thresholds, the lower and upper bounds
on length are independent of the weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {Z : ℝ} {P K p n k i j r s : ℕ} {c : Center} {x z e : ℝ}

def TestRow (P K : ℕ) (z : ℝ) (c : Center) : Prop :=
  (49 ≤ c.p → LongWord c → c.p=P ∧ slotsAt c%2=1 ∧
    P < 32*(firstOddAtLeast K+1) ∧ (orderAt c-1)*(c.p-1)*(c.p-3) < 12*usable c) ∧
  (2 ≤ c.k → ∀ t : ℕ, 2 ≤ t → t ≤ c.p → lengthFloor c t z) ∧
  (55 ≤ c.p → 278 ≤ c.k → Below c ∧ AboveFloor c ∧
    z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2))

def reducedSet (P K : ℕ) : Set ℝ :=
  {z | Screen P K z ∧ ∀ c : Center, c.fits P K → TestRow P K z c →
    0 < c.row z c.k → reference P K z ≤ c.gap z}

theorem test_row_of_le (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hs : Screen P K z) (hg : c.gap z ≤ reference P K z) : TestRow P K z c := by
  have hh := needed_of_le hp hk hc hs hg
  refine ⟨hh.1,fun ht _ hl hu => floor_of_le hl hu ht hs.1.1 hg,fun hw ht => ?_⟩
  have hu : Below c := lt_of_not_ge fun hl => hg.not_gt (above_screen hp hk hc hw ht hl hs)
  exact ⟨hu,above_floor hp hc hw ht hu.short hs.1.1 hg,(hh.2 hw ht).2 hu.short⟩

theorem valid_reduced (hp : 1 ≤ P) (hk : 1 ≤ K) : valid P K = reducedSet P K := by
  ext z
  constructor
  · intro hv
    exact ⟨valid_screen hp hk hv,fun c hc _ => (valid_iff hp hk hv.1).mp hv c hc⟩
  rintro ⟨hs,he⟩
  apply (valid_iff hp hk hs.1.1).mpr
  intro c hc hi
  exact le_of_not_gt fun hg => hg.not_ge (he c hc (test_row_of_le hp hk hc hs hg.le) hi)

theorem universal_reduced : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → AtMostTwo (reducedSet P K) := by
  constructor
  · intro h P K hp hk
    rw [← valid_reduced hp hk]
    exact h P K hp hk
  intro h P K hp hk
  rw [valid_reduced hp hk]
  exact h P K hp hk

end Patterns.Weighted.AxisFlow
