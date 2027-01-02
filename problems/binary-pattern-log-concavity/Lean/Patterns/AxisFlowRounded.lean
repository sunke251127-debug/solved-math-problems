import Patterns.AxisFlowReduced

/-!
# Lower bound for the entire finite row

The lower bound ignores all boundary contributions.
It holds at every slot count with the prescribed reserve.
The rounded cost remains integral in the odd case.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_rounded (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n i a) (hs : s ≤ R) (hc : Half p n i a s)
    (hk : 0 < keep n s) :
    reduced ((p:ℝ)*keep n s) m.z i*tier m p n 0 (a+i*p/2) s ≤ tier m p n i a s := by
  have hp' : 1 ≤ p := by omega
  have hu : 0 < (p:ℝ)*keep n s := by positivity
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    match i with
    | 0 => simp [reduced_zero]
    | 1 =>
      have hl := deep_single_lower m hp hr ha hs hc
        (reduced_pos hu m.hz 0).le (fun _ h g => ih 0 (by decide) h g)
      rw [reduced_zero,mul_one] at hl
      rw [reduced_one,expand_one]
      exact hl.trans (le_add_of_nonneg_right (mul_nonneg m.hb
        (deep_pos m hp' (ha.fewer (by decide : 0 ≤ 1)) (by omega)).le))
    | j+2 =>
      have hl := deep_single_lower m hp hr ha hs hc
        (reduced_pos hu m.hz (j+1)).le (fun _ h g => ih (j+1) (by omega) h g)
      have hv := ih j (by omega) ((ha.step le_rfl).fewer (by omega : j ≤ j+1))
        (hc.step le_rfl).fewer
      rw [half_jump] at hv
      rw [reduced_step hu,add_mul,expand_two]
      exact add_le_add hl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv m.hz)

theorem rounded (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) (hc : Half p n i a s)
    (hk : 0 < keep n s) :
    reduced ((p:ℝ)*keep n s) m.z i*tier m p n 0 (a+i*p/2) s ≤ tier m p n i a s :=
  deep_rounded m (by omega) hr (ha.deep hp) hs hc hk

end Patterns.Weighted.AxisFlow
