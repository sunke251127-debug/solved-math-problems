import Patterns.SpaceCompare
import Patterns.RatioTable

/-!
# Bounding the final failures by explicit integer tables

For j≤P and bounded scores, all failures at sufficiently large
weights are captured by a finite table using the weak integer
inequality. Every strict entry fails on a common final ray.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint Set Filter

variable {P K J : ℕ} {c : Center}

def possible (P K : ℕ) (c : Center) :=
  ∃ m v, Strip c m v ∧ threshold c m v ≤ pressure P K c m v

def definite (P K : ℕ) (c : Center) :=
  ∃ m v, Strip c m v ∧ threshold c m v < pressure P K c m v

def outer (P K J : ℕ) := {c ∈ Ratio.candidates P K J | possible P K c}

def inner (P K J : ℕ) := {c ∈ Ratio.candidates P K J | definite P K c}

def failing (P K J : ℕ) (z : ℝ) := {c : Center | c.k ≤ J ∧ fails P K c z}

theorem required (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P)
    (h : ∃ᶠ z : ℝ in atTop, fails P K c z) : possible P K c := by
  obtain ⟨z,hz,hz'⟩ := (h.and_eventually (eventually_ge_atTop (0:ℝ))).exists
  have hn := Ratio.short hp hj h
  have hh : 2 < c.p := lt_of_not_ge fun he => hn.not_ge (Ratio.small he hz' hz.2.2.le)
  obtain ⟨l,m,u,hl,hm,hu⟩ := neighbors (by omega : 2 ≤ c.p) hz' hz.2.2.le
  obtain ⟨_,_,v,hv⟩ := restrict hh hn hl hm hu (excess hp h hl hm hu)
  exact ⟨m,v,hv,hv.needed hp h⟩

theorem sufficient (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (h : definite P K c) :
    ∀ᶠ z : ℝ in atTop, fails P K c z := by
  obtain ⟨_,_,he,ht⟩ := h
  exact he.wins hp hk hc ht

theorem outer_finite (P K J : ℕ) : (outer P K J).Finite :=
  (Ratio.finite P K J).subset fun _ h => h.1

theorem inner_subset (P K J : ℕ) : inner P K J ⊆ outer P K J := by
  rintro c ⟨hc,m,v,hv,h⟩
  exact ⟨hc,m,v,hv,h.le⟩

theorem sandwich (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, inner P K J ⊆ failing P K J z ∧ failing P K J z ⊆ outer P K J := by
  have hl : ∀ᶠ z : ℝ in atTop, ∀ c ∈ inner P K J, fails P K c z :=
    (eventually_all_finite ((outer_finite P K J).subset (inner_subset P K J))).mpr
      fun _ hc => sufficient hp hk hc.1.1 hc.2
  have hu : ∀ᶠ z : ℝ in atTop, ∀ c ∈ Ratio.candidates P K J, fails P K c z → possible P K c := by
    apply (eventually_all_finite (Ratio.finite P K J)).mpr
    intro c _
    by_cases h : possible P K c
    · exact Eventually.of_forall fun _ _ => h
    have he : ∀ᶠ z : ℝ in atTop, ¬fails P K c z := by
      by_contra hn
      exact h (required hp hj hn)
    exact he.mono fun _ hh hf => (hh hf).elim
  filter_upwards [hl,hu,Ratio.table hp hk hj J] with z hl' hu' ht
  refine ⟨fun c hc => ⟨hc.1.2.1,hl' c hc⟩,?_⟩
  rintro c ⟨hi,hc⟩
  have he := ht c hc.1 hi hc.2.1 hc.2.2.le
  exact ⟨he,hu' c he hc⟩

end Patterns.Weighted.Space
