import Patterns.AxisFlowStemRectangle

/-!
# Room from the upper neighbor

A matching covers at most two vertices per marked step.
Positivity in the next degree thus leaves a positive number
of unused positions in the Newton estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem cut (he : m.boundary=(e.toNat:ℝ)) (r : ℕ)
    (hn : n+(r+e.toNat)/2 < r+s+a) : row m 1 s n r a=0 := by
  have hv {j : ℕ} (h : n < s+j) : shifted n s j=0 := by
    rw [shifted]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    rfl
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hv (by omega)
    | 1 =>
      rw [row]
      simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,he]
      cases e <;> norm_num at hn ⊢
      · exact hv (by omega)
      rw [hv (j:=a+1) (by omega),hv (j:=a) (by omega),add_zero]
    | j+2 =>
      rw [row]
      simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
      rw [ih (j+1) (by omega) (by omega),ih j (by omega) (by omega),mul_zero,add_zero]

theorem room (he : m.boundary=(e.toNat:ℝ)) (hr : r ≤ s+1)
    (hi : 0 < fixed m n (r+1) (s+1)) :
    r ≤ n ∧ s+1 ≤ n-r+(r+e.toNat)/2 := by
  have ht : (r+1)+(s+1)+0 ≤ n+(r+1+e.toNat)/2 :=
    le_of_not_gt fun h => hi.ne' (cut he _ h)
  have he' : e.toNat ≤ 1 := by cases e <;> decide
  omega

end Stem

end Patterns.Weighted.AxisFlow
