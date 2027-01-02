import Patterns.AxisFlowTransportPairedShift

/-!
# Using the displacement available in a reverse pair

For d extra hits, the lower entry on the opposite side has at least
(p−2)d+1 more units of length. Fit as many as floor((3d+1)/4)
two-part shifts, then use one free part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem paired_slots (hp : 5 ≤ p) (d : ℕ) :
    (p-1)*((3*d+1)/4) ≤ (p-2)*d+1 := by
  have hd : (3*d+1)/4 ≤ d := by omega
  have hh := Nat.mul_le_mul_left (p-5) hd
  rw [show p-1=p-5+4 by omega,show p-2=p-5+3 by omega,Nat.add_mul,Nat.add_mul]
  omega

theorem PairFrame.reverse_slots (F : PairFrame p k s r w i j)
    (ht : n=sliceStart p s r i a+(t+2)) (hv : n=sliceStart p s w j a+v) :
    (p-2)*(i-j)+1+t ≤ v := by
  have hw := F.near'
  have hj := F.lt
  have he : (p-2)*(i-j)+(p-2)*j=(p-2)*i := by rw [← Nat.mul_add,Nat.sub_add_cancel hj.le]
  unfold sliceStart at ht hv
  omega

theorem score_rate_trim (hp : 5 ≤ p) (hs : 3 ≤ s) (hv : (p-2)*d+1+t ≤ v)
    (hu : u ≤ q+2*((3*d+1)/4)+1) :
    scoreRate p (s-1) u v ≤ scoreRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hh := score_rate_gates hp' (s-1) u (q+2*((3*d+1)/4)+1-u) v
  rw [Nat.add_sub_of_le hu] at hh
  apply hh.trans
  have he := score_rate_free hp' (s-1) (q+2*((3*d+1)/4)) 1 v
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at he
  apply he.trans
  apply le_trans _ (score_rate_delays (by omega : 2 ≤ p) (by omega : 2 ≤ s) q t ((3*d+1)/4))
  apply score_rate_falls hp'
  have hl := paired_slots hp d
  omega

end Patterns.Weighted.AxisFlow
