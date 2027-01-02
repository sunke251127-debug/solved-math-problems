import Patterns.AxisFlowDoubleStep

/-!
# Uniform moment estimates through excess 100004

Only the first two induction values use the
unweighted binomial bounds. The general case uses
the preceding two rows, for all smaller excesses.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem DoubleRoot.bound (h : DoubleRoot z t e) (hs : 1000000 ≤ s)
    (hr : 50000 ≤ r) (hj : j ≤ 100004) : doubleBox z t e s r j := by
  induction r using Nat.strong_induction_on generalizing j with
  | h r ih =>
    by_cases hu : r ≤ 50001
    · exact h.seed hs hj hr hu
    cases j with
    | zero =>
      rw [doubleBox,double_zero h.nonneg,pow_zero,pow_zero,mul_one,mul_one]
      exact h.zero_bounds hr
    | succ j =>
      obtain ⟨a,ha⟩ : ∃ a, r=a+2 := ⟨r-2,by omega⟩
      subst r
      exact h.advance hs hj (ih a (by omega) (j:=j+1) (by omega) (by omega))
        (ih (a+1) (by omega) (j:=j+1) (by omega) (by omega))
        (ih (a+1) (by omega) (j:=j) (by omega) (by omega))

end Patterns.Weighted.AxisFlow
