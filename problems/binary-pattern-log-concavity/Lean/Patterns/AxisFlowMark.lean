import Patterns.AxisFlowKernel
import Patterns.AxisBandMoment

/-!
# Differentiation marks a double tile

The polynomial kernel has a recursively marked version
which is its ordinary derivative. The identity is stated
even at weight zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

theorem mark_deriv (p n s r a : ℕ) (z : ℝ) :
    HasDerivAt (main p n s r a) (marked p n s r a z) z := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hasDerivAt_const z (shifted n s a)
    | 1 => exact hasDerivAt_const z (∑ i ∈ range p, shifted n s (a+i+1))
    | j+2 =>
      have hh : HasDerivAt (fun x => ∑ i ∈ range p, main p n s (j+1) (a+i+1) x)
          (∑ i ∈ range p, marked p n s (j+1) (a+i+1) z) z :=
        HasDerivAt.fun_sum (A:=fun i => main p n s (j+1) (a+i+1))
          fun i _ => ih (j+1) (by omega) _
      have ht := hh.add ((hasDerivAt_id' z).mul (ih j (by omega) (a+p)))
      rw [one_mul] at ht
      exact ht

end Patterns.Weighted.AxisFlow
