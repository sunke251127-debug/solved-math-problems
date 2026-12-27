import Patterns.DimerSignPeaks
import Patterns.DimerSignRatio
import Patterns.DimerSignTranslate

/-!
# The tiling weights satisfy the two interval hypotheses

The ordinary ratios give unimodality of each product. The diagonal
ratios give the reflection inequality at the required center.
Both comparisons include the endpoints of the support.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {d : ℤ}

def multiplicity (a d t i : ℤ) := tiles a i * tiles (a+d) (t-i)

theorem multiplicity_cast (a d t i : ℤ) :
    (multiplicity a d t i:ℝ) = W a i * W (a+d) (t-i) := by
  rw [multiplicity,Nat.cast_mul,tiles_cast,tiles_cast]

theorem multiplicity_peaks (a d t : ℤ) : Peaks (multiplicity a d t) := by
  apply peaks
  intro i j h
  have he := W_cross (a+d) (show t-(j+1) ≤ t-(i+1) by omega)
  rw [show t-(j+1)+1=t-j by omega,show t-(i+1)+1=t-i by omega,mul_comm,
    mul_comm (W (a+d) (t-j))] at he
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_mul,multiplicity_cast,
    multiplicity_cast,multiplicity_cast,multiplicity_cast,mul_mul_mul_comm,
    mul_mul_mul_comm (W a (i+1))]
  exact mul_le_mul (W_cross a h) he (mul_nonneg (W_nonneg _ _) (W_nonneg _ _))
    (mul_nonneg (W_nonneg _ _) (W_nonneg _ _))

theorem multiplicity_right (a t : ℤ) (hd : 0 ≤ d) :
    RightOf (multiplicity a d t) (t-d) := by
  intro i hi
  have he := translate a (show i ≤ t-d-i by omega) hd
  rw [show t-d-i+d=t-i by omega] at he
  rw [← Nat.cast_le (α:=ℝ),multiplicity_cast,multiplicity_cast,
    show t-(t-d-i)=i+d by omega,mul_comm (W a (t-d-i))]
  exact he

theorem multiplicity_covers (a d t : ℤ) : Covers (Icc 0 t) (multiplicity a d t) := by
  intro i hi
  have hv : 0 < (multiplicity a d t i:ℝ) := by exact_mod_cast hi
  rw [multiplicity_cast] at hv
  have hx : 0 < W a i := by
    by_contra hh
    exact hv.not_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) (W_nonneg _ _))
  have hy : 0 < W (a+d) (t-i) := by
    by_contra hh
    exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hh))
  exact mem_Icc.mpr ⟨(W_bounds hx).1,sub_nonneg.mp (W_bounds hy).1⟩

end Patterns.Weighted.DimerSign
