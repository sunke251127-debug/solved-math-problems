import Patterns.AxisFlowStemDegree

/-!
# The width-one row as a polynomial coefficient

Taking one marked step removes a unit of length and two
vertices. The extra free factor is 1+X in the degree series.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset Conv

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

def fixed (m : Model Z) (n r s : ℕ) := row m 1 s n r 0

theorem fixed_nn (m : Model Z) (n r s : ℕ) : 0 ≤ fixed m n r s :=
  Fibre.row_nn _ _ _ _ _ _

theorem fixed_step (m : Model Z) (r s : ℕ) (hn : 1 ≤ n) :
    fixed m n (r+2) s = fixed m (n-1) (r+1) s + m.z*fixed m (n-1) r s := by
  unfold fixed
  rw [row]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [row_shift m 1 s n (r+1) 1,if_pos hn,row_shift m 1 s n r 1,if_pos hn]

theorem fixed_coeff (he : m.boundary=(e.toNat:ℝ)) (r s : ℕ) (hn : r ≤ n) :
    fixed m n r s = ((1+X)^(n-r)*factor m.z e r).coeff s := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    match r with
    | 0 => simp [fixed,row,shifted,factor,coeff_one_add_X_pow]
    | 1 =>
      have hh : (1+X)^(n-1)*factor m.z e 1 =
          (1+X)^(n-1)+C (e.toNat:ℝ)*(1+X)^n := by
        rw [factor,show (1+X:ℝ[X])^n=(1+X)^(n-1)*(1+X) by
          rw [← pow_succ,Nat.sub_add_cancel hn]]
        ring
      rw [hh,coeff_add,coeff_C_mul]
      simp [coeff_one_add_X_pow,fixed,row,shifted,show 0 < n by omega,he]
    | j+2 =>
      rw [fixed_step m _ _ (by omega),ih (j+1) (by omega) (n:=n-1) (by omega),
        ih j (by omega) (n:=n-1) (by omega),← coeff_C_mul,← coeff_add]
      congr 1
      rw [show n-1-(j+1)=n-(j+2) by omega,show n-1-j=n-(j+2)+1 by omega,
        pow_succ _ (n-(j+2)),factor]
      ring

end Stem

end Patterns.Weighted.AxisFlow
