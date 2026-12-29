import Patterns.AxisFlowTransportRead

/-!
# The lower score at either missing length

Both length coefficients are strictly below the cap. The ratio
of the two position counts is bounded before applying the binomial
estimate, so the result needs no condition on the total word length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem choose_back (hi : 1 ≤ i) (hr : 2*i+1 ≤ r) :
    (i:ℝ)*((r-i-1).choose i:ℝ) ≤
      ((r-2*i:ℕ):ℝ)*((r-i+1).choose (i-1):ℝ) := by
  have he := Nat.choose_succ_right_eq (r-i-1) (i-1)
  rw [Nat.sub_add_cancel hi,show r-i-1-(i-1)=r-2*i by omega,mul_comm,mul_comm _ (r-2*i)] at he
  have hh : i*(r-i-1).choose i ≤ (r-2*i)*(r-i+1).choose (i-1) := by
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  exact_mod_cast hh

theorem edge_boxes (hp : 5 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1)
    (ha : 0 ≤ A) (he : EdgeRate p A) :
    (q:ℝ)*((p-2:ℕ):ℝ)^2*boxes p (s-1) (q-1) t ≤
      ((q:ℝ)+2)*A*boxes p s (q+2) (p-2-2+t) := by
  have hp' : EdgeRate (p-2+2) A := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ p)]
  have hh := edge_count (by omega : 3 ≤ p-2) (by omega : q+4 ≤ s+q) hq ht ha hp'
  rw [boxes_near (by omega : t < p),boxes_near (by omega : p-2-2+t < p),
    Nat.choose_symm_add (a:=s-1+(q-1)),Nat.choose_symm_add (a:=s+(q+2)),
    show s-1+(q-1)=s+q-2 by omega,
    show s+(q+2)+(p-2-2+t)=s+q+(p-2)+t by omega]
  exact hh

end Patterns.Weighted.AxisFlow
