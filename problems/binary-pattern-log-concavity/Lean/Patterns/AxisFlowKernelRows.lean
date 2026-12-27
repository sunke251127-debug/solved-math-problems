import Patterns.AxisFlowKernelAdd

/-!
# The full recurrence dominates the rounded midpoint

Each ordinary step uses the compensated estimate.
The two-slot step translates the midpoint exactly.
The sign of the boundary term is sufficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_walk (m : Model Z) (hp : 4 ≤ p) (hs : 3 ≤ s) (a : ℕ)
    (hc : Compensated p n s)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ b, A*twin m p n b s (i*p) ≤ tier m p n i b s) :
    (p:ℝ)*A*twin m p n a s ((i+1)*p) ≤ walk m p n i a s := by
  rw [Nat.succ_mul]
  have hl := mul_le_mul_of_nonneg_left (base_shift m hp hs a (i*p) hc) hA
  have hu : A*(∑ t ∈ range p, twin m p n (a+t+1) s (i*p)) ≤ walk m p n i a s := by
    rw [mul_sum,walk]
    apply sum_le_sum
    intro t _
    exact h _
  linarith only [hl,hu]

theorem midpoint_lower (m : Model Z) (hp : 4 ≤ p) (hs : 3 ≤ s)
    (i a : ℕ) (hc : Compensated p n s) :
    reduced p m.z i*twin m p n a s (i*p) ≤ tier m p n i a s := by
  have hp' : 1 ≤ p := by omega
  have hu : 0 < (p:ℝ) := by positivity
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    match i with
    | 0 =>
      rw [reduced_zero,one_mul,zero_mul,twin]
      change (tier m p n 0 a s + tier m p n 0 a s)/2 ≤ tier m p n 0 a s
      exact le_of_eq (by ring)
    | 1 =>
      have hl := base_walk m hp hs a hc (reduced_pos hu m.hz 0).le
        (ih 0 (by decide))
      rw [reduced_zero,mul_one] at hl
      rw [reduced_one,expand_one]
      exact hl.trans (le_add_of_nonneg_right (mul_nonneg m.hb
        (base_nn m p n a s)))
    | j+2 =>
      have hl := base_walk m hp hs a hc (reduced_pos hu m.hz (j+1)).le
        (ih (j+1) (by omega))
      have hv := ih j (by omega) (a+p)
      rw [twin_jump] at hv
      rw [reduced_step hu,add_mul,expand_two]
      exact add_le_add hl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv m.hz)

end Patterns.Weighted.AxisFlow
