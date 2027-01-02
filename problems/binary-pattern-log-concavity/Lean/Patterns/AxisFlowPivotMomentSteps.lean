import Patterns.AxisFlowTransportTangentLoss

/-!
# Three bounds for a larger width

From width eighteen the factor p−1 in the endpoint inequality
is at least seventeen. This reduces the losses to 9/136 for
the first two steps and 27/272 for the third.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideMoment

def firstWeight (X Y : ℝ) := (31*X+1)/32-9*Y/136
def nextWeight (X Y : ℝ) := (31*X+1)/32-1-9*(Y+1)/136
def lastWeight (X Y : ℝ) := (31*X+1)/32-2-27*(Y+2)/272

theorem first_step (hp : 18 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    firstWeight ((s:ℝ)+q) t*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have hp' : (18:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(9/136)*((p:ℝ)-1)*s := by
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) s),hr']
  apply le_trans _ (bounded_trade (by omega) (by omega) hq ha t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  unfold firstWeight
  linarith only [hr']

theorem next_step (hp : 18 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    nextWeight ((s:ℝ)+q) t*boxes p (s-1) q (t+1) ≤ ((t:ℝ)+2)*boxes p (s-2) q (t+2) := by
  have hp' : (18:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(9/136)*((p:ℝ)-1)*((s-1:ℕ):ℝ) := by
    have hh : (q:ℝ) ≤ ((s-1:ℕ):ℝ) := by exact_mod_cast (by omega : q ≤ s-1)
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) (s-1)),hh]
  have he := bounded_trade (by omega : 2 ≤ p) (by omega : 1 ≤ s-1) hq ha (t+1)
  rw [show s-1-1=s-2 by omega,Nat.cast_succ,show (t:ℝ)+1+1=t+2 by ring] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  rw [nextWeight,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  linarith only [hr']

end WideMoment

end Patterns.Weighted.AxisFlow
