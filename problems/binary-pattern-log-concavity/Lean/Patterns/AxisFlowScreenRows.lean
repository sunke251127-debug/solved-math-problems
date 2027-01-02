import Patterns.AxisFlowScreen
import Patterns.FiniteAxisUniversal

/-!
# A length-restricted test for the two-interval theorem

The reference is unchanged. For all positive cutoffs
the same test removes long rows at large widths and
scores. Keep the short rows only below their explicit
activity threshold. The actual score is still unbounded.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

def Needed (P K : ℕ) (z : ℝ) (c : Center) : Prop :=
  (49 ≤ c.p → LongWord c → c.p=P ∧ slotsAt c%2=1 ∧
    P < 32*(firstOddAtLeast K+1) ∧ (orderAt c-1)*(c.p-1)*(c.p-3) < 12*usable c) ∧
  (55 ≤ c.p → 278 ≤ c.k → ¬LongWord c ∧
    (ShortWord c → z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2)))

def restrictedSet (P K : ℕ) : Set ℝ :=
  {z | Screen P K z ∧ ∀ c : Center, c.fits P K → Needed P K z c →
    0 < c.row z c.k → reference P K z ≤ c.gap z}

theorem needed_of_le (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hs : Screen P K z)
    (hg : c.gap z ≤ reference P K z) : Needed P K z c := by
  constructor
  · intro hw hl
    obtain ⟨he,ht,ho,_⟩ := long_remainder hp hk hc hw hl hs.1.1 hg
    exact ⟨he,ho,ht,long_lower hp hk hc hw hl hs.1.1 hg⟩
  intro hw ht
  exact ⟨fun hl => hg.not_gt (long_screen hp hk hc hw ht hl hs),
    fun hu => short_contact hp hc hw ht hu hs.1.1 hg⟩

theorem valid_restricted (hp : 1 ≤ P) (hk : 1 ≤ K) : valid P K = restrictedSet P K := by
  ext z
  constructor
  · intro hv
    exact ⟨valid_screen hp hk hv,fun c hc _ => (valid_iff hp hk hv.1).mp hv c hc⟩
  rintro ⟨hs,he⟩
  apply (valid_iff hp hk hs.1.1).mpr
  intro c hc hi
  exact le_of_not_gt fun hg => hg.not_ge (he c hc (needed_of_le hp hk hc hs hg.le) hi)

theorem universal_restricted : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → AtMostTwo (restrictedSet P K) := by
  constructor
  · intro h P K hp hk
    rw [← valid_restricted hp hk]
    exact h P K hp hk
  intro h P K hp hk
  rw [valid_restricted hp hk]
  exact h P K hp hk

end Patterns.Weighted.AxisFlow
