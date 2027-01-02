import Patterns.AxisFlowTransportTangentLoss

/-!
# Three steps retaining the bounded parts

Put X = s+q. The common lower approximation (31X+1)/32
uses q+1 ≤ s. The third step has a larger loss since the
remaining free order can fall below q.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def momentA (X Y : ℝ) := (31*X+1)/32-Y/8
def momentB (X Y : ℝ) := (31*X+1)/32-1-(Y+1)/8
def momentC (X Y : ℝ) := (31*X+1)/32-2-3*(Y+2)/16

theorem moment_first (hp : 10 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    momentA ((s:ℝ)+q) t*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have hp' : (10:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(1/8)*((p:ℝ)-1)*s := by
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) s),hr']
  apply le_trans _ (bounded_trade (by omega) (by omega) hq ha t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  unfold momentA
  linarith only [hr']

theorem moment_second (hp : 10 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    momentB ((s:ℝ)+q) t*boxes p (s-1) q (t+1) ≤ ((t:ℝ)+2)*boxes p (s-2) q (t+2) := by
  have hp' : (10:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(1/8)*((p:ℝ)-1)*((s-1:ℕ):ℝ) := by
    have hh : (q:ℝ) ≤ ((s-1:ℕ):ℝ) := by exact_mod_cast (by omega : q ≤ s-1)
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) (s-1)),hh]
  have he := bounded_trade (by omega : 2 ≤ p) (by omega : 1 ≤ s-1) hq ha (t+1)
  rw [show s-1-1=s-2 by omega,Nat.cast_succ,show (t:ℝ)+1+1=t+2 by ring] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  rw [momentB,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  linarith only [hr']

end Patterns.Weighted.AxisFlow
