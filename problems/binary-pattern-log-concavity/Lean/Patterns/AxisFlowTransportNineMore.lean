import Patterns.AxisFlowTransportNineSteps

/-!
# The second and third corrections at width nine

In the last step use 2q ≤ 3(s−2).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_second (hp : 9 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    nineB ((s:ℝ)+q) t*boxes p (s-1) q (t+1) ≤ ((t:ℝ)+2)*boxes p (s-2) q (t+2) := by
  have hp' : (9:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(9/64)*((p:ℝ)-1)*((s-1:ℕ):ℝ) := by
    have hh : (q:ℝ) ≤ ((s-1:ℕ):ℝ) := by exact_mod_cast (by omega : q ≤ s-1)
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) (s-1)),hh]
  have he := bounded_trade (by omega : 2 ≤ p) (by omega : 1 ≤ s-1) hq ha (t+1)
  rw [show s-1-1=s-2 by omega,Nat.cast_succ,show (t:ℝ)+1+1=t+2 by ring] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  rw [nineB,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  linarith only [hr']

theorem nine_third (hp : 9 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    nineC ((s:ℝ)+q) t*boxes p (s-2) q (t+2) ≤ ((t:ℝ)+3)*boxes p (s-3) q (t+3) := by
  have hp' : (9:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(27/128)*((p:ℝ)-1)*((s-2:ℕ):ℝ) := by
    have hh : 2*(q:ℝ) ≤ 3*((s-2:ℕ):ℝ) := by exact_mod_cast (by omega : 2*q ≤ 3*(s-2))
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) (s-2)),hh]
  have he := bounded_trade (by omega : 2 ≤ p) (by omega : 1 ≤ s-2) hq ha (t+2)
  rw [show s-2-1=s-3 by omega,Nat.cast_sub (by omega : 2 ≤ s),Nat.cast_add] at he
  push_cast at he
  rw [show (t:ℝ)+2+1=t+3 by ring] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  rw [nineC]
  linarith only [hr']

end Patterns.Weighted.AxisFlow
