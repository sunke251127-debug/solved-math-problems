import Patterns.AxisFlowMeanContact
import Patterns.AxisFlowTight

/-!
# The remaining long-word obstruction at high cutoffs

In a third component obstruction the long case
would have to miss the finite mean bound. The
contact can be chosen inside the first-order cap.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem Tight.misses_mean (h : Tight P K z c) (hp : 1 ≤ P) (hk : 278 ≤ K)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) (hl : LongWord c) :
    ∃ hz : 0 ≤ z,
      ¬EnoughMean (c.atWeight z hz).model c.p (usable c) (slotsAt c) (orderAt c) := by
  obtain ⟨hb,hf|⟨ht,hu,hx,he⟩⟩ := h
  · exact (hf.2.2 hl).elim
  obtain ⟨hc,_,hg⟩ := ht.2.2.1
  have hz := ht.1.1
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) P)
    (Nat.cast_le.mpr (le_max_left P 55)) 2) (by norm_num : (0:ℝ) ≤ 756)
  have hx' : 700 ≤ z/(P:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hw,hx,sq_nonneg (P:ℝ)]
  exact ⟨hz,mean_contact hb.1 hk hp hc hz hl hg.le ha hx'
    (hg.ge.trans_lt hu.1) (fun hh => hg.ge.trans_lt (he hh))⟩

end Patterns.Weighted.AxisFlow
