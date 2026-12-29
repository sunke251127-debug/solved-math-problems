import Patterns.AxisFlowStemEndpoint

/-!
# An odd row with no boundary term

The first three adjacent binomials are related by two
linear identities. The second identity converts the two-term
lower bound to the numerator in the polynomial comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

def oddNum (z : ℝ) (i s t : ℕ) := ((i:ℝ)+1)*z*((s:ℝ)+t)+4*t

theorem odd_center (he : m.boundary=0) (hi : 2 ≤ i) (hn : n=i+1+s+t) :
    m.z^i*oddNum m.z i s t*shifted n s (i+1) ≤
      m.z*((s:ℝ)+t)*fixed m n (2*i+1) s := by
  have h := longer he hi n s 0
  rw [zero_add] at h
  have hx := (Fibre.adjacent_choose hn).2
  unfold oddNum fixed
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (s:ℝ)+t by positivity),
    congrArg (fun q : ℝ => 4*m.z^i*q) hx]

theorem odd (he : m.boundary=0) (hi : 2 ≤ i) (hs : s=2*i+1 ∨ s=2*i+2)
    (hn : n=i+1+s+t) (ht : 1 ≤ t) (hz : 1 ≤ m.z) (hw : m.z ≤ 9/2)
    (hu : 0 < fixed m n (2*i+1) s)
    (hd : ((s:ℝ)+1)*((t:ℝ)+1)*(fixed m n (2*i) (s-1)*fixed m n (2*i+2) (s+1)) ≤
      (s:ℝ)*t*(fixed m n (2*i) s*fixed m n (2*i+2) s)) :
    Third.target m.z < (((2*i+1:ℕ):ℝ)+1)*(1-
      fixed m n (2*i) (s-1)*fixed m n (2*i+2) (s+1)/fixed m n (2*i+1) s^2) := by
  have hz' : 0 < m.z := zero_lt_one.trans_le hz
  refine endpoint_gain hn hz' hu ?_ ?_ hd (odd_center he hi hn)
    (odd_loss m (by omega) n) ?_
  · unfold oddNum
    positivity
  · have h : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
    positivity
  simpa only [oddTest,oddNum,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] using odd_valid hi hs ht hz hw

end Stem

end Patterns.Weighted.AxisFlow
