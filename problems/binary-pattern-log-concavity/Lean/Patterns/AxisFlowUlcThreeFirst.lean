import Patterns.AxisFlowUlcThreeTail

/-!
# The two short binomial comparisons

At length d or d+1, the once-translated coefficient is a binomial
coefficient of order five. Clearing the factorial gives a polynomial
with nonnegative coefficients after separating width two in the
second comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem three_near (ht : t < d+2) :
    (hitSquare d ⊛ threePile) t = ((t+5).choose 5:ℝ) := by
  rw [hitSquare,Length.assoc,show t+5=3+2+t by omega]
  exact boxes_near (s:=3) (q:=2) ht

theorem three_near_prior (ht : t < d+2) :
    prior (hitSquare d ⊛ threePile) t = ((t+4).choose 5:ℝ) := by
  cases t with
  | zero => simp [prior,Nat.choose_eq_zero_of_lt (by decide : 4 < 5)]
  | succ t =>
    rw [prior,three_near (by omega : t < d+2),show t+1+4=t+5 by omega]

theorem three_zero (d : ℕ) :
    2*((d:ℝ)+2)^2*prior (hitSquare d ⊛ threePile) (d+0)*threePile 0 ≤
      (hitSquare d ⊛ threePile) (d+0)^2 := by
  have he : threePile 0 = 1 := by simp [threePile,boxes]
  rw [three_near_prior (by omega : d+0 < d+2),three_near (by omega : d+0 < d+2),he,
    hit_quintic,hit_quintic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem three_one (d : ℕ) :
    2*((d:ℝ)+2)^2*prior (hitSquare d ⊛ threePile) (d+1)*threePile 1 ≤
      (hitSquare d ⊛ threePile) (d+1)^2 := by
  have he : threePile 1 = 4 := by
    change ((4:ℕ).choose 3:ℝ) = 4
    exact_mod_cast (show (4:ℕ).choose 3 = 4 by decide)
  rw [three_near_prior (by omega : d+1 < d+2),three_near (by omega : d+1 < d+2),he,
    hit_quintic,hit_quintic,← sub_nonneg]
  cases d with
  | zero => norm_num
  | succ d =>
    push_cast
    ring_nf
    positivity

end Patterns.Weighted.AxisFlow
