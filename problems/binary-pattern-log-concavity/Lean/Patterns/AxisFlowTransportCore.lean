import Patterns.AxisFlowTransportWalk

/-!
# Matching two counts of the same index before merging boundaries

A single order comparison handles any additional number of sites
on the second side. The binomial factors have the same direction
of comparison as the length arrays.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem choose_outer (hi : i ≤ q) (hq : q ≤ w) :
    (q.choose i:ℝ)*((w+1).choose i:ℝ) ≤ ((q+1).choose i:ℝ)*(w.choose i:ℝ) := by
  have hl := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq q i)
  have hr := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq w i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ q+1)] at hl
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ w+1)] at hr
  push_cast at hl hr
  have hh : 0 < (w:ℝ)+1-i := by
    have he : (i:ℝ) ≤ w := by exact_mod_cast (hi.trans hq)
    linarith
  have hd : ((q:ℝ)+1-i)*(w+1) ≤ ((q:ℝ)+1)*(w+1-i) := by
    have he : (q:ℝ) ≤ w := by exact_mod_cast hq
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)]
  apply le_of_mul_le_mul_right _ (show 0 < ((q:ℝ)+1)*(w+1-i) by positivity)
  calc
    _ = ((q.choose i:ℝ)*(q+1))*(((w+1).choose i:ℝ)*(w+1-i)) := by ring
    _ = ((q+1).choose i:ℝ)*(w.choose i:ℝ)*(((q:ℝ)+1-i)*(w+1)) := by
      rw [hl,← hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem core_outer (hp : 1 ≤ p) (hr : r ≤ w) (s n i a : ℕ) :
    Space.core p s n r i a * Space.core p (s+2) n (w+1) i a ≤
      Space.core p (s+1) n (r+1) i a * Space.core p (s+1) n w i a := by
  rcases lt_or_ge r (2*i) with hi|hi
  · rw [Space.over hi,zero_mul]
    exact mul_nonneg (Space.core_nn _ _ _ _ _ _) (Space.core_nn _ _ _ _ _ _)
  unfold Space.core
  rw [show w+1-i=w-i+1 by omega,show r+1-i=r-i+1 by omega,
    show w+1-2*i=w-2*i+1 by omega,show r+1-2*i=r-2*i+1 by omega,
    mul_mul_mul_comm,mul_mul_mul_comm (↑((r-i+1).choose i):ℝ)]
  exact mul_le_mul (choose_outer (by omega : i ≤ r-i) (by omega : r-i ≤ w-i))
    (walk_cross hp (by omega : r-2*i ≤ w-2*i) s _ n)
    (mul_nonneg (Space.walk_nn _ _ _ _ _) (Space.walk_nn _ _ _ _ _)) (by positivity)

end Patterns.Weighted.AxisFlow
