import Patterns.AxisFlowUlcCost

/-!
# Changing the hit index by one on either side

These are polynomial identities for the three dimer multiplicities.
Keeping them free of division allows them to be applied before any
assumption on the signs of the individual length coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_choose_left (hi : 1 ≤ i) (hm : n = q+i) :
    ((n+1).choose (i-1):ℝ)*((q:ℝ)+2)*(q+1) = ((n:ℝ)+1)*i*(n.choose i:ℝ) := by
  have he := Nat.choose_mul_succ_eq n (i-1)
  have hh := Nat.choose_succ_right_eq n (i-1)
  rw [show n+1-(i-1)=q+2 by omega] at he
  rw [Nat.sub_add_cancel hi,show n-(i-1)=q+1 by omega] at hh
  have h : (n+1).choose (i-1)*(q+2)*(q+1) = (n+1)*i*n.choose i := by
    rw [← he]
    calc
      _ = (n+1)*(n.choose (i-1)*(q+1)) := by ring
      _ = _ := by rw [← hh]; ring
  exact_mod_cast h

theorem hit_choose_right (hq : 2 ≤ q) (hm : n = q+i) :
    ((n-1).choose (i+1):ℝ)*((i:ℝ)+1)*n = (n.choose i:ℝ)*q*(q-1:ℝ) := by
  have he := Nat.choose_mul_succ_eq (n-1) i
  have hh := Nat.choose_succ_right_eq (n-1) i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),show n-i=q by omega] at he
  rw [show n-1-i=q-1 by omega] at hh
  have h : (n-1).choose (i+1)*(i+1)*n = n.choose i*q*(q-1) := by
    rw [hh,← he]
    ring
  rw [show (q:ℝ)-1 = ((q-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]]
  exact_mod_cast h

end Patterns.Weighted.AxisFlow
