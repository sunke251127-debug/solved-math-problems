import Patterns.AxisFlowTailSaddle
import Patterns.LongPatternScores

/-!
# A score window for the small-width family

Below the compact weight ceiling all missing tests
above the chosen score window come from widths at
least 55. At those widths a short row at its saddle
suffices, with the original reference unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem compact_window (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hJ : 1000000000000000000 ≤ J+1) (hz : 0 ≤ z) (ht : z < 1187800) :
    z ∈ valid P K ↔ z ∈ LongPattern.window P K J ∧
      ∀ c : Center, c.fits P K → J < c.k → 55 ≤ c.p → Below c →
        0 < c.row z c.k → reference P K z ≤ c.gap z := by
  constructor
  · intro h
    exact ⟨LongPattern.valid_subset hp hk hj h,fun c hc _ _ _ =>
      (valid_iff hp hk hz).mp h c hc⟩
  rintro ⟨h,h'⟩
  apply (valid_iff hp hk hz).mpr
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp hk hj hz).mp h c hc hs hi
  have hh : 1000000000000000000 ≤ c.k := hJ.trans hs
  rcases lt_or_ge c.p 55 with hw|hw
  · exact (compact_score hp hk hc (by omega) hh hz ht hi).le
  rcases le_or_gt z 1 with hu|hu
  · exact (unit_strict hp hk ⟨hz,hu⟩ c hc hi).le
  by_contra! hg
  have hl : z/(c.p:ℝ)^2 ≤ 506 := by
    have hw' : (55:ℝ) ≤ c.p := by exact_mod_cast hw
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht,pow_le_pow_left₀ (by norm_num) hw' 2]
  obtain ⟨x,H,hr⟩ := wide_saddle hp hk hc hw (by omega) (zero_lt_one.trans hu) hl hi hg.le
  exact hg.not_ge (h' c hc hs hw hr.2.2.2.1 hi)

end Patterns.Weighted.AxisFlow
