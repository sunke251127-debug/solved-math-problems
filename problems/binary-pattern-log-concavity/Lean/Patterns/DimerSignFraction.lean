import Patterns.DimerSignRoot
import Patterns.DimerSignFinite
import Patterns.DimerSignPlain

/-!
# An exact expression in reciprocal weight

At odd length the powers of the weight cancel from the
loss. The numerator and denominator now have the same
monotonicity before the sign reversal in the numerator.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {p : Frame} {b : ℕ} {x y z : ℝ}

def Frame.central (p : Frame) (b : ℕ) := reverseAt b p.mid

theorem Frame.central_pos (hr : p.r=2*b+1) (hx : 0 ≤ x) : 0 < p.central b x := by
  have h := reverse_le (n:=b) (f:=p.mid) (fun i _ => p.mid_nonneg i) le_rfl hx
  rw [reverse_zero] at h
  exact (Frame.middle_pos hr).trans_le h

theorem Frame.central_le (p : Frame) (b : ℕ) (hx : 0 ≤ x) (hl : x ≤ y) :
    p.central b x ≤ p.central b y :=
  reverse_le (fun i _ => p.mid_nonneg i) hx hl

theorem Frame.middle_reverse (hr : p.r=2*b+1) (hz : 0 < z) :
    p.value z = z^b * p.central b z⁻¹ := by
  have he : evaluate b p.mid z = evaluate p.r p.mid z :=
    cutoff_eq _ _ (by omega) (fun i hi => p.mid_out (by omega))
  rw [Frame.value,← he,reverse_eval _ _ hz,Frame.central]

theorem Frame.fraction (hr : p.r=2*b+1) (hz : 0 < z) :
    -p.normalized z / z =
      ((p.k:ℝ)+1) * (-p.reversed z⁻¹) / (p.central b z⁻¹)^2 := by
  have hm := Frame.central_pos hr (inv_pos.mpr hz).le
  rw [Frame.normalized,p.reverse_eq hz,Frame.middle_reverse hr hz,hr,
    mul_comm (z^(2*b+1)),mul_comm (z^b) (p.central b z⁻¹),← neg_div,← mul_neg,← neg_mul]
  exact principal hm hz b

end Patterns.Weighted.DimerSign
