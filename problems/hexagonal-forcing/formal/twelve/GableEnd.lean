import GableJoint
import ReefReport
import ShoreTree13
import ShoreTree20
import ShoreTree27
import ShoreTree29
import ShoreTree32

/-! Exact number of all 84-cell optima of order ten, both with and without the identification of reflections. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem remaining :
    CountsClasses (Tail twiceRows) 157179 :=
  (five_last ShoreTree13.verified.number ShoreTree20.verified.number
    ShoreTree27.verified.number ShoreTree29.verified.number ShoreTree32.verified.number).rewrite last_iff

theorem exact_ten : Grow.N 10=2210800 :=
  total_by_rows eight_complete.1 (add_last_rows
    ShoreTree13.verified.number ShoreTree20.verified.number
    ShoreTree27.verified.number ShoreTree29.verified.number ShoreTree32.verified.number
    nineteen_further)

theorem classification_ten :
    CountsClasses (fun A => Optimal A 10) 2210800 ∧
    CountsClasses (fun A => Optimal A 10 ∧ Asymmetric A) 2209288 ∧
    CountsClasses (fun A => Optimal A 10 ∧ ¬Asymmetric A) 1512 ∧
    DirectCount (fun A => Optimal A 10) 4421076 := by
  have w : CountsClasses (fun A => Optimal A 10) (Grow.N 10) := N_complete 10
  have q := total_ten.2.2
  rw [exact_ten] at w q
  exact ⟨w,q.1,symmetry_counts_ten.1,q.2⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
