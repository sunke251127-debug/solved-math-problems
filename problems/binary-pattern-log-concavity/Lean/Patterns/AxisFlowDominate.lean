import Patterns.AxisFlowDescent

/-!
# A double tile can be replaced at the same length

Splitting p into two positive parts gives a pair of ordinary
tiles. The induced coefficient comparison can be convolved
with any nonnegative sequence, before or after a renewal.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {p : ℕ} {A F G : Coeffs}

theorem free_smooth (c : ℕ) : Smooth (parts unitPart c) := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c => exact Or.inr (free_leg c).2

theorem mono_conv (h : ∀ n, F n ≤ G n) (ha : ∀ n, 0 ≤ A n) (n : ℕ) :
    (F ⊛ A) n ≤ (G ⊛ A) n :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _) (ha _)

theorem mono_first (h : ∀ n, F n ≤ G n) (ha : ∀ n, 0 ≤ A n) (n : ℕ) :
    (A ⊛ F) n ≤ (A ⊛ G) n :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (ha _)

theorem cap_point (hp : 2 ≤ p) (n : ℕ) : point p n ≤ cappedPair p n := by
  have hh := (capped_kernel p).nn
  by_cases hn : n=p
  · subst n
    rw [point,if_pos rfl,cappedPair,convolve]
    have hu := single_le_sum (f:=fun i => capped p i * capped p (p-i))
      (fun i _ => mul_nonneg (hh i) (hh _)) (show 1 ∈ range (p+1) by simp; omega)
    simpa only [capped,if_pos (show 1 ≤ 1 ∧ 1 ≤ p by omega),
      if_pos (show 1 ≤ p-1 ∧ p-1 ≤ p by omega),one_mul] using hu
  rw [point,if_neg hn]
  exact convolve_nn hh hh _

theorem double_le (hp : 2 ≤ p) (n : ℕ) : domino p n ≤ (step p ⊛ step p) n := by
  have he : step p ⊛ step p = cappedPair p ⊛ unitPart ⊛ unitPart := by
    unfold step cappedPair
    rw [Length.assoc,Length.assoc,Length.swap unitPart (capped p)]
  rw [domino_mul,he]
  exact mono_conv (cap_point hp) (unit_kernel.product unit_kernel).nn n

theorem double_bound (hp : 2 ≤ p) (hf : Smooth F) (n : ℕ) :
    F n*(domino p ⊛ F) n ≤ (step p ⊛ F) n^2 := by
  have hh := mono_conv (double_le hp) hf.nn n
  rw [Length.assoc] at hh
  apply le_trans (mul_le_mul_of_nonneg_left hh (hf.nn _))
  rw [sq]
  exact peak (hf.extend (step_kernel _).nn) (step_kernel _).nn n

end Patterns.Weighted.AxisFlow
