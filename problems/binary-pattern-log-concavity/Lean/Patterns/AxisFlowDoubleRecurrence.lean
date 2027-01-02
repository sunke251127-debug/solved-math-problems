import Patterns.AxisFlowDoubleMass

/-!
# The exact excess recursion

For j + 1 units of excess the long monomer
contributes j + 1 copies of the preceding moment.
No truncation of the dimer sum is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_step (s r j : ℕ) (z : ℝ) :
    doubleMass s (r+2) (j+1) z = doubleMass s (r+1) (j+1) z +
    ((j:ℝ)+1)*doubleMass s (r+1) j z + z*doubleMass s r (j+1) z := by
  let n := s+(r+2)+(j+1)
  have h₁ := double_at (s:=s) (r:=r+1) (j:=j+1) (a:=1)
    (show n=s+(r+1)+(j+1)+1 by unfold n; omega) z
  have h₂ := double_at (s:=s) (r:=r+1) (j:=j) (a:=2)
    (show n=s+(r+1)+j+2 by unfold n; omega) z
  have h₃ := double_at (s:=s) (r:=r) (j:=j+1) (a:=2)
    (show n=s+r+(j+1)+2 by unfold n; omega) z
  rw [← h₁,← h₂,← h₃,doubleMass,main,sum_range_succ,sum_range_succ,
    sum_range_zero,zero_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  change ((j:ℝ)+1)*(j.factorial:ℝ)*(main 2 n s (r+1) 1 z+
    main 2 n s (r+1) 2 z+z*main 2 n s r 2 z) = _
  ring

end Patterns.Weighted.AxisFlow
