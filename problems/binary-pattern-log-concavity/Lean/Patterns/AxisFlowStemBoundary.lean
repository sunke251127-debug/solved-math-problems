import Patterns.AxisFlowStemTwoTerms

/-!
# The leading terms in the two boundary rows

At a nonzero boundary the shorter unmarked path contributes
an additional leading term. Its position depends on parity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial RowNewton

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem odd_boundary (he : m.boundary=1) (n s i : ℕ) :
    m.z^i*(shifted n s i+((i:ℝ)+1)*shifted n s (i+1)) ≤ fixed m n (2*i+1) s := by
  have hx := double_term (Weighted.bare m) n s i 0
  have hy := single_term (Weighted.bare m) n s i 0
  simp only [zero_add,show (Weighted.bare m).z=m.z by rfl] at hx hy
  change _ ≤ entryAt m 1 n (2*i+1) s
  rw [expand_row m 1 _ _ (by omega),he,one_mul,Nat.add_sub_cancel]
  unfold plain
  linarith only [hx,hy]

theorem even_boundary (he : m.boundary=1) (n s i : ℕ) :
    m.z^i*(m.z+(i:ℝ)+1)*shifted n s (i+1) ≤ fixed m n (2*i+2) s := by
  have hx := double_term (Weighted.bare m) n s (i+1) 0
  have hy := single_term (Weighted.bare m) n s i 0
  simp only [zero_add,show (Weighted.bare m).z=m.z by rfl,pow_succ,
    Nat.mul_succ] at hx hy
  change _ ≤ entryAt m 1 n (2*i+2) s
  rw [expand_row m 1 _ _ (by omega),he,one_mul,show 2*i+2-1=2*i+1 by omega]
  unfold plain
  linarith only [hx,hy]

end Stem

end Patterns.Weighted.AxisFlow
