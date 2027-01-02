import Patterns.AxisFlowPreciseContact

/-!
# A reduction to two explicit signed errors

The small actual lengths form a separate alternative.
They disappear for P ≥ 55. The quantified witness
retains the original center and weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Switch Low

variable {P K J j n : ℕ} {c : Center} {x y z w b : ℝ}

theorem precise_witness (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z, 0 < firstCoeff P (firstOddAtLeast K) z ∧
      ((c.p < 55 ∧ (Point P K .left z c ∨ Point P K .right z c)) ∨
       ∃ x, ∃ h : SaddlePoint c z x, h.range ∧ h.discrepancy) := by
  have hh : High P K := ⟨by omega,.inr (le_trans (by omega : 45000 ≤ K)
    (Nat.le_mul_of_pos_left K hp))⟩
  obtain ⟨_,_,z,_,ha,c,h|⟨h,hf⟩⟩ := tight_detail hp hh hn
  · have hc : c.fits P K := h.2.elim (fun e => e.2.2.1.1) (fun e => e.2.2.1.1)
    exact ⟨c,hc,z,ha,.inl h⟩
  have hc : c.fits P K := h.2.elim (fun e => e.1.2.2.1.1) (fun e => e.1.2.2.1.1)
  exact ⟨c,hc,z,ha,.inr (h.precise hp hk ha.le (hf (by omega)))⟩

theorem precise_wide (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧ h.discrepancy := by
  obtain ⟨c,hc,z,_,h|⟨x,H,hr,hd⟩⟩ := precise_witness (by omega : 1 ≤ P) hk hn
  · exact (h.1.not_ge (hp.trans hc.1)).elim
  exact ⟨c,hc,z,x,H,hr,hd⟩

end Patterns.Weighted.AxisFlow
