import Patterns.AxisFlowStemNewton

/-!
# A bound on the two diagonal entries

Two adjacent ratio comparisons reduce the score shift to
the Newton estimate in binomial degree.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset Conv

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem rectangle (he : m.boundary=(e.toNat:ℝ)) (hroom : r ≤ s+1) (hr : 1 ≤ r) (hnum : r ≤ n)
    (hcap : n-r+(r+e.toNat)/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hu : 0 < fixed m n r s) :
    ((s:ℝ)+1)*((t:ℝ)+1)*(fixed m n (r-1) (s-1)*fixed m n (r+1) (s+1)) ≤
      (s:ℝ)*t*(fixed m n (r-1) s*fixed m n (r+1) s) := by
  have hx := smooth m.hz
  have hl := Fibre.forward hx (by omega : r-1 ≤ s-1+1) n
  rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel hs] at hl
  have hr' := Fibre.forward hx hroom n
  have hv := newton he hnum hcap hs ht hu
  unfold fixed at *
  have hb := mul_le_mul hl hr' (mul_nonneg hu.le (Fibre.row_nn _ _ _ _ _ _))
    (mul_nonneg (Fibre.row_nn _ _ _ _ _ _) (Fibre.row_nn _ _ _ _ _ _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((s:ℝ)+1)*((t:ℝ)+1) by positivity)
  have hn := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (Fibre.row_nn m 1 s n (r-1) 0) (Fibre.row_nn m 1 s n (r+1) 0))
  nlinarith only [hm,hn]

end Stem

end Patterns.Weighted.AxisFlow
