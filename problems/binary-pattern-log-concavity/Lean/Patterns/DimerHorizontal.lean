import Patterns.DimerShift

/-! One extra free leg precedes one extra tile. This gives
the horizontal two-by-two minor needed for a diagonal estimate. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {Y Z : Coeffs} {p : ℕ}

theorem capped_order (hp : 1 ≤ p) (hy : Kernel Y)
    (hz : ∀ i, 0 ≤ Z i) (ho : Precedes (capped p ⊛ Y) (delay Z 1)) :
    Precedes Y Z := by
  intro i j hij
  have ht := ho (i+1) (j+1) (by omega)
  simp only [delay,Nat.add_sub_cancel,bounded_sum p _ hy.zero] at ht
  let A (n : ℕ) := ∑ a ∈ range p, Y (n-a)
  have hu : Y j*A i ≤ Y i*A j := by
    unfold A
    simp only [mul_sum]
    exact sum_le_sum fun a _ => hy.to_delay a i j hij
  rcases (hy.nn j).eq_or_lt with he|he
  · rw [← he,zero_mul]; exact mul_nonneg (hy.nn _) (hz _)
  have hA : 0 < A j :=
    he.trans_le (by
      simpa [A] using single_le_sum (f:=fun a => Y (j-a))
        (fun _ _ => hy.nn _) (show 0 ∈ range p from mem_range.mpr hp))
  change A j*Z i ≤ A i*Z j at ht
  apply le_of_mul_le_mul_left _ hA
  linarith only [mul_le_mul_of_nonneg_left ht (hy.nn j),mul_le_mul_of_nonneg_right hu (hz j)]

theorem horizontal {Z : ℝ} (m : Model Z) (hp : 1 ≤ p) (c : ℕ) (hb : m.boundary ≤ 1) (i : ℕ)
    (ho : ∀ t ≤ i, Ordered m p c t) :
    Precedes (unitPart ⊛ tiles m p c i) (tiles m p c (i+1)) := by
  have hs := shift m p c hb i ho
  rw [step,Length.assoc] at hs
  exact capped_order hp (prefix_kernel (ho _ le_rfl) (tiles_nn m p c i))
    (tiles_nn m p c (i+1)) hs

end Patterns.Weighted.Dimer
