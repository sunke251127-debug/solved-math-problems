import Patterns.CoverTail

/-!
# Uniform reduction on the unbounded weight axis

Compact intervals and the final ray can be treated independently.
Only the latter uses the high-score estimate at large weight.
Weights through one already satisfy strict comparison.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis LocalAxis Filter Set

variable {P K B M : ℕ} {z : ℝ}

def Boxes (P K : ℕ) := ∃ B, ∀ z : ℝ, 0 ≤ z → Rectangle P K B z

theorem enlarge (h : Rectangle P K B z) (hi : B ≤ M) : Rectangle P K M z := by
  intro c hc hb he
  rcases h c hc hb he with ⟨hw,hu⟩|⟨d,hd,hp,hk,hn,hs,hg⟩
  · exact .inl ⟨hw.trans hi,hu.trans hi⟩
  exact .inr ⟨d,hd,hp.trans hi,hk.trans hi,hn.trans hi,hs,hg⟩

theorem boxes_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Boxes P K ↔ Rectangles P K ∧ FinalBoxes P K := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨fun _ _ => ⟨B,fun z hz => h z (zero_le_one.trans hz.1)⟩,B,?_⟩
    exact (eventually_ge_atTop (0:ℝ)).mono h
  rintro ⟨hc,B,hb⟩
  obtain ⟨U,hU⟩ := eventually_atTop.mp hb
  obtain ⟨M,hM⟩ := hc (max 1 U) (le_max_left _ _)
  refine ⟨max M B,?_⟩
  intro z hz
  rcases le_total z 1 with hl|hl
  · intro c he hs hh
    exact (hh.not_gt (unit_strict hp hk ⟨hz,hl⟩ c he hs)).elim
  rcases le_total z U with hu|hu
  · exact enlarge (hM z ⟨hl,hu.trans (le_max_right _ _)⟩) (le_max_left _ _)
  exact enlarge (hU z hu) (le_max_right _ _)

theorem compact_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (he : Recovery.Estimate P K) :
    Boxes P K ↔ Rectangles P K :=
  (boxes_iff hp hk).trans (and_iff_left (final_of_estimate hp hk he))

theorem global (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : Rectangles P K) (he : Recovery.Estimate P K) :
    ∃ J, Global P K J := by
  obtain ⟨B,hB⟩ := (compact_iff hp hk he).mpr hc
  exact ⟨_,global_of_boxes hp hk hB⟩

theorem final (hp : 1 ≤ P) (hk : 1 ≤ K) (he : Recovery.Estimate P K) :
    ∃ J ≥ firstOddAtLeast K, ∀ᶠ z : ℝ in atTop, Reduces P K J z := by
  obtain ⟨B,hB⟩ := final_of_estimate hp hk he
  refine ⟨max B (firstOddAtLeast K),le_max_right _ _,?_⟩
  filter_upwards [hB,eventually_ge_atTop (0:ℝ)] with z hh hz
  exact of_rectangle hp hk (le_max_right _ _) hz hh (le_max_left _ _)

end Patterns.Weighted.Cover
