import Patterns.DimerConeOrder
import Patterns.DimerUnmarked

/-!
# A length beyond which a pair of slots is affine

The pair counts either two ordinary tiles or a double one.
The change in consecutive coefficients of the first part
is the prefix sum of a finite convolution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {p n : ℕ} {z : ℝ}

theorem cap_stop (hn : 2*p < n) : cappedPair p n = 0 := by
  unfold cappedPair convolve
  apply sum_eq_zero
  intro i _
  unfold capped
  split_ifs <;> first | omega | simp

theorem pair_affine (hn : 2*p < n) (z : ℝ) :
    pair p z (n+2) - pair p z (n+1) = pair p z (n+1) - pair p z n := by
  have hh : partialPair p (n+1) = partialPair p n := by
    rw [partialPair,unit_step,cap_stop hn,add_zero]
  have hd : domino p (n+2) = domino p (n+1)+1 := by
    rw [domino_at,domino_at,show n+2-p-1=n+1-p-1+1 by omega,Nat.cast_add,Nat.cast_one]
  have he : domino p (n+1) = domino p n+1 := by
    rw [domino_at,domino_at,show n+1-p-1=n-p-1+1 by omega,Nat.cast_add,Nat.cast_one]
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [pair_step p (n+1),pair_step p n,hh,hd,he]
  ring

theorem pair_increases (p : ℕ) (hz : 0 ≤ z) : Monotone (pair p z) := by
  apply monotone_nat_of_le_succ
  intro i
  have hh : 0 ≤ partialPair p i := convolve_nn unit_kernel.nn
    (convolve_nn (capped_kernel p).nn (capped_kernel p).nn) _
  have hd : domino p i ≤ domino p (i+1) := by
    rw [domino_at,domino_at]
    exact_mod_cast (by omega : i-p-1 ≤ i+1-p-1)
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [pair_step]
  exact add_le_add (le_add_of_nonneg_right hh) (mul_le_mul_of_nonneg_left hd hz)

end Patterns.Weighted.AxisFlow
