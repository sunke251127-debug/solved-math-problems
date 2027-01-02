import Patterns.AxisFlowTailMargin

/-!
# A uniform score truncation on the certified weight interval

The proof is pointwise in the weight. Above the
score ceiling there is strict room, including at
the certified right endpoint. The window tests
retain the original minimum score and reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_universal (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (hc : c.fits P K) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187190.2024) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  rcases le_or_gt z 1 with hw|hw
  · exact unit_strict hp hk ⟨hz,hw⟩ c hc hi
  rcases lt_or_ge c.p 55 with hl|hl
  · exact compact_score hp hk hc (by omega) hh hz (by linarith only [ht]) hi
  have hx : z/(c.p:ℝ)^2 ≤ 506 := by
    have hd : (55:ℝ) ≤ c.p := by exact_mod_cast hl
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht,pow_le_pow_left₀ (by norm_num) hd 2]
  by_contra! hg
  obtain ⟨x,H,hr⟩ := wide_saddle hp hk hc hl (by omega) (zero_lt_one.trans hw) hx hi hg
  exact hg.not_gt (H.tail_strict hr hp hk hu hc.1 hh (by linarith only [hx])
    (.inr (ht.trans (Density.Peak.universal P))) hi)

theorem tail_window (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (hJ : 1000000000000000000 ≤ J+1) (hz : 0 ≤ z) (ht : z ≤ 1187190.2024) :
    z ∈ valid P K ↔ z ∈ LongPattern.window P K J := by
  have hj : firstOddAtLeast K ≤ J := (odd_le_succ K).trans (by omega)
  refine ⟨fun h => LongPattern.valid_subset hp hk hj h,fun h => (valid_iff hp hk hz).mpr ?_⟩
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp hk hj hz).mp h c hc hs hi
  exact (tail_universal hp hk hu hc (hJ.trans hs) hz ht hi).le

end Patterns.Weighted.AxisFlow
