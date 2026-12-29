import Patterns.AxisFlowTransportShiftAll

/-!
# The two units of length in a forward comparison

Compare the lower entry with the opposite upper entry.
The remaining displacement is at most (p−2)d−1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.direct_range (F : PairFrame p k s r w i j)
    (hp' : 5 ≤ p) (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+(v+2)) :
    t ≤ v ∧ v+1 ≤ t+(p-2)*(i-j) ∧ v ≤ t+p*i := by
  have hw := F.near
  have hw' := F.near'
  have hj := F.lt
  have he : (p-2)*(i-j)+(p-2)*j=(p-2)*i := by rw [← Nat.mul_add,Nat.sub_add_cancel hj.le]
  have hu := Nat.mul_le_mul (Nat.sub_le p 2) (Nat.sub_le i j)
  unfold sliceStart at ht hv
  have hh := Nat.mul_le_mul (show 3 ≤ p-2 by omega) (show 1 ≤ i-j by omega)
  omega

theorem PairFrame.direct_fraction (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    ((r-2*i:ℕ):ℝ)*(((w-j:ℕ):ℝ)+1) ≤
      ((r-i:ℕ):ℝ)*(((w-2*j:ℕ):ℝ)+1) := by
  have h : ((r-2*i:ℕ):ℝ) ≤ ((r-i:ℕ):ℝ) := by exact_mod_cast (show r-2*i ≤ r-i by omega)
  linarith only [F.fraction hr,h]

end Patterns.Weighted.AxisFlow
