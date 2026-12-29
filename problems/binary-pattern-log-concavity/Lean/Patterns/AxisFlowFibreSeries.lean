import Patterns.AxisFlowFibreMinor
import Patterns.FourNewton

/-!
# Reversing the width-two row at any activity

For n at least twice the slot count, no binomial upper
index is negative. The coefficient identity uses the same
translated continuant as in the unit-activity calculation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Polynomial

variable {Z : ℝ} {m : Model Z} {s n r t k i : ℕ} {e : Bool}

local infixr:67 " ⊛ " => convolve

namespace Fibre

def fixed (m : Model Z) (n r s : ℕ) := row m 2 s n r 0

def law (m : Model Z) (e : Bool) : Four.Law Z := ⟨e,m.z,m.hz,m.hz'⟩

theorem fixed_nn (m : Model Z) (n r s : ℕ) : 0 ≤ fixed m n r s :=
  row_nn _ _ _ _ _ _

theorem fixed_step (m : Model Z) (r s : ℕ) (hn : 2 ≤ n) :
    fixed m n (r+2) s = fixed m (n-1) (r+1) s + fixed m (n-2) (r+1) s +
      m.z*fixed m (n-2) r s := by
  unfold fixed
  rw [row]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [row_shift m 2 s n (r+1) 1,if_pos (by omega),row_shift m 2 s n (r+1) 2,
    if_pos hn,row_shift m 2 s n r 2,if_pos hn]

theorem fixed_coeff (he : m.boundary=(e.toNat:ℝ)) (r s : ℕ) (hn : 2*r ≤ n) :
    fixed m n r s = ((1+X)^(n-2*r)*(law m e).G r).coeff s := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    match r with
    | 0 => simp [fixed,row,shifted,Four.Law.G,coeff_one_add_X_pow]
    | 1 =>
      have hh : (1+X)^(n-2*1)*(law m e).G 1 = (1+X)^(n-1)+(1+X)^(n-2)+
          C (e.toNat:ℝ)*(1+X)^n := by
        rw [Four.Law.G,show n-1=n-2+1 by omega,pow_succ]
        have ht : (1+X:ℝ[X])^n=(1+X)^(n-2)*(1+X)^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
        rw [ht]
        norm_num [law]
        ring
      rw [hh,coeff_add,coeff_add,coeff_C_mul]
      simp [coeff_one_add_X_pow,fixed,row,sum_range_succ,shifted,
        show 0 < n by omega,show 1 < n by omega,he]
    | j+2 =>
      rw [fixed_step m _ _ (by omega),ih (j+1) (by omega) (n:=n-1) (by omega),
        ih (j+1) (by omega) (n:=n-2) (by omega),ih j (by omega) (n:=n-2) (by omega),
        ← coeff_C_mul,← coeff_add,← coeff_add]
      congr 1
      let a := n-2*(j+2)
      rw [show n-1-2*(j+1)=a+1 by unfold a; omega,
        show n-2-2*(j+1)=a by unfold a; omega,show n-2-2*j=a+2 by unfold a; omega,
        pow_succ _ a,pow_add _ a 2,Four.Law.G,show (law m e).z=m.z by rfl]
      unfold a
      ring

end Fibre

end Patterns.Weighted.AxisFlow
