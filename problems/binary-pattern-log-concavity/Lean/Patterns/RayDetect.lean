import Patterns.RayContacts
import Patterns.RayChoice

/-!
# When can one score bound decide validity at every weight?

Every band eventually passes, or one fixed finite word in that band
fails for every large weight. This turns the obstruction at infinity
into a precise additional hypothesis for a test with unrestricted scores.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LocalAxis Filter Set

variable {P K J : ℕ} {S : Set ℝ}

theorem stabilizes_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Stabilizes P K S ↔ ∃ N, Table P K N S := by
  refine ⟨?_,fun ⟨_,h⟩ => stabilizes_of_table hp hk h⟩
  rintro ⟨J,hj,h⟩
  obtain ⟨N,hN⟩ := test hp hk hj
  exact ⟨N,table_of_test hp hk h (fun z _ => hN z)⟩

theorem final_band (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (∀ᶠ z : ℝ in atTop, z ∈ LongPattern.window P K J) ∨
      ∃ c : Center, c.k ≤ J ∧ ∀ᶠ z : ℝ in atTop, fails P K c z := by
  obtain ⟨N,hN⟩ := eventually_retains hp hk J
  have hs : ∀ᶠ z : ℝ in atTop, ∀ d ∈ list P K J N, ∀ w ≥ z, fails P K d z ↔ fails P K d w :=
    (eventually_all_finite (list_finite P K J N)).mpr
      fun d _ => final_piece (fails_pieces P K d)
  by_cases h : ∀ᶠ z : ℝ in atTop, z ∈ LongPattern.window P K J
  · exact .inl h
  right
  have he : ∃ᶠ z : ℝ in atTop, z ∉ LongPattern.window P K J := by
    rw [Filter.Frequently]
    exact fun hv => h (hv.mono fun _ hh => not_not.mp hh)
  obtain ⟨z,hz,hr,ht,hu⟩ :=
    (he.and_eventually (hN.and (hs.and (eventually_ge_atTop (0:ℝ))))).exists
  rw [window_iff hp hk hj hu] at hz
  push Not at hz
  obtain ⟨c,hc,hi,hb,hg⟩ := hz
  obtain ⟨d,hd,hf⟩ := hr.detect (c:=c) hp hk hi ⟨hc,hb,hg⟩
  exact ⟨d,hd.2,(eventually_ge_atTop z).mono fun w hw => (ht d hd w hw).mp hf⟩

def FinalTest (P K : ℕ) : Prop :=
  (∀ᶠ z : ℝ in atTop, z ∈ valid P K) ∨ ∃ c : Center, ∀ᶠ z : ℝ in atTop, fails P K c z

theorem final_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    FinalTest P K ↔ ∃ J ≥ firstOddAtLeast K,
      ∀ᶠ z : ℝ in atTop, z ∈ valid P K ↔ z ∈ LongPattern.window P K J := by
  constructor
  · rintro (hv|⟨c,hc⟩)
    · exact ⟨_,le_rfl,hv.mono fun _ h => iff_of_true h (valid_subset hp hk le_rfl h)⟩
    let J := max (firstOddAtLeast K) c.k
    have hj : firstOddAtLeast K ≤ J := le_max_left _ _
    refine ⟨J,hj,?_⟩
    filter_upwards [hc] with z h
    exact ⟨fun hv => valid_subset hp hk hj hv,fun hv =>
      (h.2.2.not_ge (hv.2.1 ⟨c,h.1,le_max_right _ _,h.2.1,rfl⟩)).elim⟩
  rintro ⟨J,hj,h⟩
  rcases final_band hp hk hj with hv|⟨c,_,hc⟩
  · exact .inl ((h.and hv).mono fun _ he => he.1.mpr he.2)
  exact .inr ⟨c,hc⟩

theorem global_test (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (∃ N, Table P K N univ) ↔ DetectsBoth P K ∧ FinalTest P K := by
  rw [← stabilizes_iff hp hk,detects_iff hp hk,final_iff hp hk]
  constructor
  · rintro ⟨J,hj,h⟩
    exact ⟨fun _ _ => ⟨J,hj,fun z _ => h z (mem_univ _)⟩,
      J,hj,Eventually.of_forall fun z => h z (mem_univ _)⟩
  rintro ⟨hc,J,hj,h⟩
  obtain ⟨U,hU⟩ := eventually_atTop.mp h
  obtain ⟨M,hm,he⟩ := hc (Icc 0 U) isCompact_Icc
  refine ⟨max M J,hj.trans (le_max_right _ _),?_⟩
  intro z _
  refine ⟨fun hv => valid_subset hp hk (hj.trans (le_max_right M J)) hv,?_⟩
  intro hv
  rcases le_total z U with hz|hz
  · exact (he z ⟨hv.1,hz⟩).mpr (window_anti hp hk hm (le_max_left _ _) hv)
  exact (hU z hz).mpr (window_anti hp hk hj (le_max_right _ _) hv)

end Patterns.Weighted.Ray
