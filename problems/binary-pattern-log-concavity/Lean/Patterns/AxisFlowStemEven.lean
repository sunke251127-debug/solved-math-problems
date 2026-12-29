import Patterns.AxisFlowStemOdd

/-!
# An even row with a nonzero boundary

The leading terms alone cover the endpoint product in
this case. There is no upper restriction on the weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem even (he : m.boundary=1) (hi : 1 ≤ i) (hk : k=2*i+1 ∨ k=2*i+2)
    (hn : n=i+1+k+t) (ht : 1 ≤ t) (hz : 1 ≤ m.z)
    (hu : 0 < fixed m n (2*i+2) k)
    (hd : ((k:ℝ)+1)*((t:ℝ)+1)*(fixed m n (2*i+1) (k-1)*fixed m n (2*i+3) (k+1)) ≤
      (k:ℝ)*t*(fixed m n (2*i+1) k*fixed m n (2*i+3) k)) :
    Third.target m.z < ((k:ℝ)+1)*(1-
      fixed m n (2*i+1) (k-1)*fixed m n (2*i+3) (k+1)/fixed m n (2*i+2) k^2) := by
  have hz' : 0 < m.z := zero_lt_one.trans_le hz
  refine endpoint_gain (L:=m.z+(i:ℝ)+1) (D:=1) hn hz' hu (by positivity)
    zero_lt_one hd ?_ (even_loss hz he (by omega) n) (even_valid hi hk ht hz)
  rw [one_mul]
  exact even_boundary he n k i

end Stem

end Patterns.Weighted.AxisFlow
