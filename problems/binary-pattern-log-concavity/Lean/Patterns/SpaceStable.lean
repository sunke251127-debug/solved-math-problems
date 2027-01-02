import Patterns.SpaceCandidates
import Patterns.SpaceCheck

/-!
# The whole set of failing centers stabilizes

This statement concerns all failures, even away from the lower
envelope. Once the scores are bounded and j≤P, the set itself
is constant. The common onset is existential.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint Set Filter

variable {P K J : ℕ} {c : Center}

def exactSet (P K J : ℕ) := {c ∈ outer P K J | lateTest P K c = true}

theorem exact_finite (P K J : ℕ) : (exactSet P K J).Finite :=
  (outer_finite P K J).subset fun _ h => h.1

theorem stable (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, failing P K J z = exactSet P K J := by
  have hh : ∀ᶠ z : ℝ in atTop, ∀ c ∈ outer P K J,
      fails P K c z ↔ c.fits P K ∧ lateTest P K c = true :=
    (eventually_all_finite (outer_finite P K J)).mpr fun c _ => late hp K c
  filter_upwards [hh,sandwich hp hk hj J] with z he hs
  apply Set.Subset.antisymm
  · intro c hc
    exact ⟨hs.2 hc,((he c (hs.2 hc)).mp hc.2).2⟩
  intro c hc
  exact ⟨hc.1.1.2.1,(he c hc.1).mpr ⟨hc.1.1.1,hc.2⟩⟩

theorem exact_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    c ∈ exactSet P K J ↔ c.k ≤ J ∧ c.fits P K ∧ lateTest P K c = true := by
  refine ⟨fun h => ⟨h.1.1.2.1,h.1.1.1,h.2⟩,fun h => ?_⟩
  obtain ⟨z,he,ht⟩ := ((stable hp hk hj J).and (late hp K c)).exists
  rw [← he]
  exact ⟨h.1,ht.mpr h.2⟩

theorem strict_outside (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      c ∉ exactSet P K J → reference P K z < c.gap z := by
  filter_upwards [stable hp hk hj J,Ratio.no_contacts hp hk hj J] with z he hn c hc hi hb hx
  have hl : reference P K z ≤ c.gap z := by
    by_contra! h
    rw [← he] at hx
    exact hx ⟨hi,hc,hb,h⟩
  exact hl.lt_of_ne fun h => hn c hi ⟨hc,hb,h.symm⟩

theorem narrow (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      c.p ≤ 4 → reference P K z < c.gap z := by
  filter_upwards [strict_outside hp hk hj J] with z h c hc hi hb hw
  apply h c hc hi hb
  rintro ⟨⟨_,m,v,hs,_⟩,_⟩
  exact (show c.p < 5 by omega).not_ge hs.wide

end Patterns.Weighted.Space
