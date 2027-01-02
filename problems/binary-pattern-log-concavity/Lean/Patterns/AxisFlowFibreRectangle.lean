import Patterns.AxisFlowFibreNewton

/-!
# From fixed-degree products to adjacent scores at width two

Two ratio comparisons at the same binomial degree transport
the Newton gain to the two diagonal neighbors. No upper bound
on z or on the word length is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv

variable {Z : ℝ} {m : Model Z} {s n r t k i : ℕ} {e : Bool}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem rectangle (he : m.boundary=(e.toNat:ℝ)) (hroom : r ≤ s+1) (hr : 1 ≤ r) (hnum : 2*r ≤ n)
    (hcap : n-2*r+3*(r+e.toNat)/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hu : 0 < fixed m n r s) :
    ((s:ℝ)+1)*((t:ℝ)+1)*(fixed m n (r-1) (s-1)*fixed m n (r+1) (s+1)) ≤
      (s:ℝ)*t*(fixed m n (r-1) s*fixed m n (r+1) s) := by
  have hx := Fibre.short_path (Or.inl (show 2=2 by rfl)) m.hz
  have hl := forward hx (by omega : r-1 ≤ s-1+1) n
  rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel hs] at hl
  have hr' := forward hx hroom n
  have hv := newton he hnum hcap hs ht hu
  unfold fixed at *
  have hb := mul_le_mul hl hr' (mul_nonneg hu.le (row_nn _ _ _ _ _ _))
    (mul_nonneg (row_nn _ _ _ _ _ _) (row_nn _ _ _ _ _ _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((s:ℝ)+1)*((t:ℝ)+1) by positivity)
  have hn := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (row_nn m 2 s n (r-1) 0) (row_nn m 2 s n (r+1) 0))
  nlinarith only [hm,hn]

end Fibre

end Patterns.Weighted.AxisFlow
