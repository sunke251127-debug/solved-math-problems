import Patterns.AxisFlowTwinShift
import Patterns.AxisFlowReduced

/-!
# The midpoint comparison at every slot count

The double step is an equality at either parity.
The ordinary step uses the gain separately on the
two adjacent integer offsets from the preceding row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem twin_step (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) (hc : Compensated p n s)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ b, Room p R n i b → A*twin m p n b s (i*p) ≤ tier m p n i b s) :
    (p:ℝ)*A*twin m p n a s ((i+1)*p) ≤ walk m p n i a s := by
  have he := ha.last (le_rfl : a+(i+1)*p ≤ a+(i+1)*p)
  rw [Nat.succ_mul] at he ⊢
  have hl := mul_le_mul_of_nonneg_left (twin_sum m hp hr he hs hc) hA
  have hu : A*(∑ t ∈ range p, twin m p n (a+t+1) s (i*p)) ≤ walk m p n i a s := by
    rw [mul_sum,walk]
    apply sum_le_sum
    intro t ht
    have := mem_range.mp ht
    exact h _ (ha.step (by omega))
  linarith only [hl,hu]

theorem twin_jump (m : Model Z) (a p n s i : ℕ) :
    twin m p n (a+p) s (i*p) = twin m p n a s ((i+2)*p) := by
  rw [twin,twin,show (i+2)*p=i*p+2*p by ring,
    show a+p+i*p/2=a+(i*p+2*p)/2 by omega,
    show a+p+(i*p+1)/2=a+(i*p+2*p+1)/2 by omega]

theorem twin_rows (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) (hc : Compensated p n s) :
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
      have hl := twin_step m hp hr ha hs hc (reduced_pos hu m.hz 0).le
        (fun _ h => ih 0 (by decide) h)
      rw [reduced_zero,mul_one] at hl
      rw [reduced_one,expand_one]
      exact hl.trans (le_add_of_nonneg_right (mul_nonneg m.hb
        (tier_pos m hp' (ha.fewer (by decide : 0 ≤ 1)) (by omega)).le))
    | j+2 =>
      have hl := twin_step m hp hr ha hs hc (reduced_pos hu m.hz (j+1)).le
        (fun _ h => ih (j+1) (by omega) h)
      have hv := ih j (by omega) ((ha.step le_rfl).fewer (by omega : j ≤ j+1))
      rw [twin_jump] at hv
      rw [reduced_step hu,add_mul,expand_two]
      exact add_le_add hl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv m.hz)

end Patterns.Weighted.AxisFlow
