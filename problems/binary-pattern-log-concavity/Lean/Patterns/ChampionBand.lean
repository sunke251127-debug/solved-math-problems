import Patterns.ChampionMinimum
import Patterns.CriticalOrderBand

/-!
# The eventual minimizing positions in every bounded score band

First stabilize the set of failures. Because at least one listed
score survives the cutoff, the minimum among these failures is also
the infimum over all supported words.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Joint Filter Permanent

variable {P K J k : ℕ} {z : ℝ} {c : Center}

def finalScore (P K J : ℕ) := if P=5 then min J 7 else K

theorem active_last (hJ : 5 ≤ J) (hz : s < z) :
    Active P K J z k ↔ k=finalScore P K J := by
  by_cases hp : P=5
  · have hr := ordered.2.trans hz
    rw [Active,finalScore,if_pos hp,if_pos hp]
    constructor
    · rintro (⟨rfl,h⟩|⟨rfl,h₆,_,h⟩|⟨rfl,h₇,_⟩)
      · have := h.resolve_right hr.not_ge
        rw [min_eq_left (show J ≤ 7 by omega)]
        omega
      · have := h.resolve_right hz.not_ge
        rw [min_eq_left (show J ≤ 7 by omega)]
        omega
      exact (min_eq_right h₇).symm
    rintro rfl
    by_cases h₆ : J < 6
    · refine .inl ⟨?_,.inl h₆⟩
      rw [min_eq_left (show J ≤ 7 by omega)]
      omega
    by_cases h₇ : J < 7
    · refine .inr (.inl ⟨?_,by omega,hr.le,.inl h₇⟩)
      rw [min_eq_left h₇.le]
      omega
    exact .inr (.inr ⟨min_eq_right (by omega),by omega,hz.le⟩)
  rw [Active,finalScore,if_neg hp,if_neg hp]

theorem last_position (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J)
    (hz : s < z) : Minimum P K J z c ↔ Position P (finalScore P K J) c := by
  have hz' := ordered.1.trans (ordered.2.trans hz)
  rw [minimum_iff hs hj (by linarith)]
  simp only [active_last ((odd hs).1.trans hj) hz,exists_eq_left]

theorem eventual_band (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center,
      CriticalOrder.bandBest P K J c z ↔ Minimum P K J z c := by
  obtain ⟨hp,_,hk,_,_,_⟩ := bounds hs
  have he := Permanent.stable (by omega : 1 ≤ P) (by omega : 1 ≤ K) (odd hs).2 (le_max_left 14 J)
  filter_upwards [he,eventually_ge_atTop (200:ℝ)] with z hx hz c
  have hf (d : Center) (hd : d.k ≤ J) : fails P K d z ↔ Listed P K d := by
    have ht : d.k ≤ max 14 J := hd.trans (le_max_right _ _)
    rw [← show d ∈ Space.failing P K (max 14 J) z ↔ fails P K d z from and_iff_right ht,
      hx,Set.mem_setOf_eq]
  constructor
  · rintro ⟨hi,hc,hb,hl⟩
    obtain ⟨d,hd,hu,_⟩ := exists_minimum hs hj hz
    have hw := (hf d hu).mpr hd
    have hg : c.gap z ≤ d.gap z := hl.2 ⟨d,hw.1,hu,hw.2.1,rfl⟩
    refine ⟨(hf c hi).mp ⟨hc,hb,hg.trans_lt hw.2.2⟩,hi,?_⟩
    exact fun v hv ht => hl.2 ⟨v,hv.fits,ht,hv.support (by linarith),rfl⟩
  rintro ⟨hc,hi,hl⟩
  have hw := (hf c hi).mpr hc
  refine ⟨hi,hw.1,hw.2.1,⟨c,hw.1,hi,hw.2.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,hu,hb,rfl⟩
  by_contra! h
  exact h.not_ge (hl v ((hf v hu).mp ⟨hv,hb,h.trans hw.2.2⟩) hu)

theorem winners (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center,
      CriticalOrder.bandBest P K J c z ↔ Position P (finalScore P K J) c := by
  filter_upwards [eventual_band hs hj,eventually_gt_atTop s] with z he hz c
  exact (he c).trans (last_position hs hj hz)

theorem formula (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z : ℝ in atTop, IsLeast (LongPattern.scores P K J z) (row P (finalScore P K J) z) := by
  filter_upwards [eventual_band hs hj,eventually_gt_atTop s] with z he hz
  have hu := ordered.1.trans (ordered.2.trans hz)
  obtain ⟨c,hc⟩ := exists_minimum hs hj (show 200 ≤ z by linarith)
  have hp := (last_position hs hj hz).mp hc
  rw [← at_position hc.1 hp (by linarith)]
  exact ((he c).mpr hc).2.2.2

end Patterns.Weighted.Champion
