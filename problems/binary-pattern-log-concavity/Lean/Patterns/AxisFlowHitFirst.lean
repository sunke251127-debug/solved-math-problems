import Patterns.AxisFlowHitRows
import Patterns.AxisBandFirstWindow

/-!
# Paired coefficient conditions for the first cutoff

If the linear loss is at most four fifths of the
weight, the known strict interval covers the rest.
For variable losses the condition need only be
checked past the pair threshold and below the
uniform cutoff for the central score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

theorem hit_first (h : HitPairs c.k (4/5) 0 (hitCoeff c (c.k-1)) (hitCoeff c c.k)
    (hitCoeff c (c.k+1))) (hu : HitULC (slotsAt c) (hitCoeff c c.k))
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  rcases le_or_gt z (5/4) with hl|hl
  · exact AxisBand.first_window_strict ⟨hz,hl⟩ hi
  exact (AxisBand.reference_one z).trans_lt (by
    linarith only [hl,hit_gap h hu (by norm_num) le_rfl hz hi])

theorem first_hit_test (hz : 0 ≤ z)
    (ht : ∀ c : Center, 4 ≤ c.p → AxisBand.past c.p z → 4 ≤ c.k → c.k < 10^160 →
      c.three → 2*c.k+c.p ≤ c.n+4 → (LongWord c → z < 3*(c.p:ℝ)) →
      HitULC (slotsAt c) (hitCoeff c c.k) ∧
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A*z+B/4 ≤ (4*z-2)/3 ∧
          HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1))) :
    z ∈ valid 1 1 := by
  apply (AxisBand.first_window_iff hz).mpr
  intro c hp he hk hc hn
  have hi := ((c.three_iff hz (by omega)).mp hc).2.1
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  rcases lt_or_ge c.k (10^160) with hs|hs
  · by_contra! hg
    have hl (h : LongWord c) : z < 3*(c.p:ℝ) := by
      by_contra! hh
      have hy := (loaded_contact le_rfl le_rfl hf hp h hz hh hg.le).1
      omega
    obtain ⟨hu,A,B,ha,hb,hh,hr⟩ := ht c hp he hk hs hc hn hl
    linarith only [hg,hh,AxisBand.reference_one z,hit_gap hr hu ha hb hz hi]
  exact ((initialRange.low (P:=1) (K:=1) le_rfl (by decide)).strict le_rfl hf hs
    (AxisBand.first_cap hz) hi).le

end Patterns.Weighted.AxisFlow
