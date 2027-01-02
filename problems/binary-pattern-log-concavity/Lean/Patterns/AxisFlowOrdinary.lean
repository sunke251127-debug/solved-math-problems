import Patterns.AxisFlowDominate

/-!
# Lower bounds by retaining specified double tiles

An ordinary tile can be placed before or after a removed
double tile. Iteration keeps the entire residual row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ}

def ordinary (m : Model Z) (p c i n : ℕ) :=
  (step p ⊛ tiles m p c i) n

theorem ordinary_nn (m : Model Z) (p c i n : ℕ) : 0 ≤ ordinary m p c i n :=
  convolve_nn (step_kernel p).nn (tiles_nn m p c i) n

theorem recurrence (m : Model Z) (p c i n : ℕ) :
    tiles m p c (i+2) n = ordinary m p c (i+1) n + m.z * tiles m p (c+2) i (n-p) := by
  rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul,double_shift,ordinary]

theorem retain_double (m : Model Z) (p c i n : ℕ) :
    m.z * ordinary m p (c+2) i (n-p) ≤ ordinary m p c (i+2) n := by
  have hh (t : ℕ) : (m.z • (domino p ⊛ tiles m p c i)) t ≤ tiles m p c (i+2) t := by
    rw [recurrence,Pi.smul_apply,smul_eq_mul,double_shift]
    exact le_add_of_nonneg_left (ordinary_nn _ _ _ _ _)
  have he : domino p ⊛ step p ⊛ tiles m p c i =
      delay (step p ⊛ tiles m p (c+2) i) p := by
    rw [Length.swap,show domino p ⊛ tiles m p c i =
      delay (tiles m p (c+2) i) p from funext (double_shift m p c i)]
    rw [Length.comm,delay_product _ _ _ ((tiles_free m p (c+2) i).zero (by omega)),
      Length.comm (tiles _ _ _ _)]
  have hv := mono_first hh (step_kernel p).nn n
  rw [right_scale,Length.swap,he,Pi.smul_apply,smul_eq_mul] at hv
  exact hv

theorem retain_many (m : Model Z) (p c b i n : ℕ) :
    m.z^b * ordinary m p (c+2*b) i (n-b*p) ≤ ordinary m p c (i+2*b) n := by
  induction b generalizing c n with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ 2 b,← Nat.add_assoc i,show c+(2*b+2)=c+2+2*b by omega,
      Nat.succ_mul b p,show n-(b*p+p)=n-p-b*p by omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (c+2) (n-p)) m.hz).trans
      (retain_double m p c (i+2*b) n)

end Patterns.Weighted.AxisFlow
