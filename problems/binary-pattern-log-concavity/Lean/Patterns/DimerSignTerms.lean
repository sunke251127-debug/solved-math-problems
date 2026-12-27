import Patterns.DimerSignTwo

/-!
# Evaluate the four factors at an even boundary

The central slack w may be zero. Every right-neighbor term
with negative slack vanishes by the same formula.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {N l w : ℤ} {s : ℕ}

theorem middle_even (hl : 0 ≤ l) (hw : w=N-s-l) (e : ℝ) :
    block N s (2*l) e l = D s w := by
  rw [block,coef_out _ _ (by omega : l < 0 ∨ 2*l-1 < 2*l),mul_zero,add_zero,
    coef,last_even hl,one_mul,show N-s-2*l+l=w by omega]

theorem middle_odd (hl : 0 ≤ l) (hw : w=N-s-l-1) (e : ℝ) :
    block N s (2*l+1) e l = ((l:ℝ)+1)*D s w + e*D s (w+1) := by
  rw [block,add_sub_cancel_right,coef,coef,last_odd hl,last_even hl,one_mul,
    show N-s-(2*l+1)+l=w by omega,show N-s-2*l+l=w+1 by omega]

theorem middle_previous (hl : 1 ≤ l) (hw : w=N-s-l) :
    block N s (2*l) 1 (l-1) =
      (l:ℝ)*(l+1)/2*D s (w-1) + l*D s w := by
  rw [block,one_mul,coef,coef,previous_even (by omega),before_even hl,
    show N-s-2*l+(l-1)=w-1 by omega,show N-s-(2*l-1)+(l-1)=w by omega]

theorem left_last (hl : 1 ≤ l) (hw : w=N-(s+1:ℕ)-l) :
    block N s (2*l-1) 1 (l-1) =
      (l:ℝ)*D s (w+1) + D s (w+2) := by
  rw [show 2*l-1=2*(l-1)+1 by omega,
    middle_odd (show 0 ≤ l-1 by omega) (by omega : w+1=N-s-(l-1)-1),
    Int.cast_sub,Int.cast_one,sub_add_cancel,one_mul,show w+1+1=w+2 by omega]

theorem right_last (hl : 0 ≤ l) (hw : w=N-(s+1:ℕ)-l) :
    block N (s+2) (2*l+1) 1 l =
      ((l:ℝ)+1)*D (s+2) (w-2) + D (s+2) (w-1) := by
  rw [middle_odd hl (by omega : w-2=N-(s+2:ℕ)-l-1),one_mul,
    show w-2+1=w-1 by omega]

end Patterns.Weighted.DimerSign
