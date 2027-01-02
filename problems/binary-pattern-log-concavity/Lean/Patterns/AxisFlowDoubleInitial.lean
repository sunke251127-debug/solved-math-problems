import Patterns.AxisFlowDoubleSingle

/-!
# Bounds before normalization

At width two, both the dimer and two shortest singles
cover two units. Their common total weight is the same
at the lower and upper binomial endpoints.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_raw (hz : 0 ≤ z) (n s r a : ℕ) :
    pol z r*shifted n s (a+r) ≤ main 2 n s r a z ∧
    main 2 n s r a z ≤ pol z r*shifted n (s+r) a := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simp [pol,main]
    | 1 =>
      have hh := double_single hz n s 0 a (ih 0 (by decide))
      simpa only [pol,main] using hh
    | r+2 =>
      obtain ⟨hl,hu⟩ := double_single hz n s (r+1) a (ih (r+1) (by omega))
      obtain ⟨ha,hb⟩ := ih r (by omega) (a+2)
      rw [pol,main,add_mul,add_mul,mul_assoc z,mul_assoc z]
      constructor
      · rw [show a+(r+2)=a+2+r by omega] at hl ⊢
        exact add_le_add hl (mul_le_mul_of_nonneg_left ha hz)
      apply add_le_add hu
      apply mul_le_mul_of_nonneg_left _ hz
      apply hb.trans
      rw [← Nat.add_assoc s r 2]
      exact mul_le_mul_of_nonneg_left (double_two_shift _ _ _) (pol_pos hz _).le

theorem double_empty (hz : 0 ≤ z) (h : n < a+s+r) :
    main 2 n s r a z = 0 := by
  have hu := (double_raw hz n s r a).2
  rw [shift_zero (by omega : n < a+(s+r)),mul_zero] at hu
  exact le_antisymm hu (main_nn _ _ _ _ _ hz)

end Patterns.Weighted.AxisFlow
