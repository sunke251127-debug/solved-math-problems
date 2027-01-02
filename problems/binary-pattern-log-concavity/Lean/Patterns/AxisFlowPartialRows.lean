import Patterns.AxisFlowBudget

/-!
# A common reduction across the whole recursion

A jump consumes p units of the budget and removes
two slots. A single step consumes at most p and
removes one. Both preserve the same comparison weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t M r : ℕ} {X Y L U : ℝ}

theorem partial_step (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) (hb : a+(i+1)*p ≤ M) (hc : Allowance p n s M)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ b, Room p R n i b → b+i*p ≤ M →
      A*twin m p n b s (i*p) ≤ tier m p n i b s) :
    effective p n s M*A*twin m p n a s ((i+1)*p) ≤ walk m p n i a s := by
  have he := ha.last (le_rfl : a+(i+1)*p ≤ a+(i+1)*p)
  rw [Nat.succ_mul] at hb he ⊢
  have hl := mul_le_mul_of_nonneg_left (partial_sum m hp hr he hs hb hc) hA
  have hu : A*(∑ t ∈ range p, twin m p n (a+t+1) s (i*p)) ≤ walk m p n i a s := by
    rw [mul_sum,walk]
    apply sum_le_sum
    intro t ht
    have := mem_range.mp ht
    exact h _ (ha.step (by omega)) (by omega)
  linarith only [hl,hu]

theorem partial_rows (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) (hb : a+i*p ≤ M) (hc : Allowance p n s M) :
    reduced (effective p n s M) m.z i*twin m p n a s (i*p) ≤ tier m p n i a s := by
  have hp' : 1 ≤ p := by omega
  have hu := hc.pos
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    match i with
    | 0 =>
      rw [reduced_zero,one_mul,zero_mul,twin]
      change (tier m p n 0 a s + tier m p n 0 a s)/2 ≤ tier m p n 0 a s
      exact le_of_eq (by ring)
    | 1 =>
      have hl := partial_step m hp hr ha hs hb hc (reduced_pos hu m.hz 0).le
        (fun _ h => ih 0 (by decide) h)
      rw [reduced_zero,mul_one] at hl
      rw [reduced_one,expand_one]
      exact hl.trans (le_add_of_nonneg_right (mul_nonneg m.hb
        (tier_pos m hp' (ha.fewer (by decide : 0 ≤ 1)) (by omega)).le))
    | j+2 =>
      have hl := partial_step m hp hr ha hs hb hc (reduced_pos hu m.hz (j+1)).le
        (fun _ h => ih (j+1) (by omega) h)
      have hv := ih j (by omega) ((ha.step le_rfl).fewer (by omega : j ≤ j+1))
        (by rw [show (j+2)*p=j*p+2*p by ring] at hb; omega)
      rw [twin_jump] at hv
      rw [reduced_step hu,add_mul,expand_two]
      exact add_le_add hl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv m.hz)

end Patterns.Weighted.AxisFlow
