import Patterns.AxisFlowZone

/-!
# Positivity and the zeroth binomial order

The mass at order zero is independent of the initial offset
as long as every branch fits. The width is a natural number
and need not be identified with a field of the model.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

def weightSum (m : Model Z) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => p + m.boundary
  | j+2 => p * weightSum m p (j+1) + m.z * weightSum m p j

theorem tier_mass (m : Model Z) (h : Room p R n i a) :
    tier m p n i a 0 = weightSum m p i := by
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    match i with
    | 0 => simp [tier_zero m p n a 0 h.le,weightSum]
    | 1 =>
      rw [tier_one,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
      have hh (t : ℕ) (ht : t ∈ range p) : tier m p n 0 (a+t+1) 0 = 1 := by
        rw [ih 0 (by decide) (h.step (by have := mem_range.mp ht; omega)),weightSum]
      rw [sum_congr rfl hh,ih 0 (by decide) (h.fewer (by decide : 0 ≤ 1))]
      simp [weightSum]
    | j+2 =>
      rw [tier_two,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
      have hh (t : ℕ) (ht : t ∈ range p) :
          tier m p n (j+1) (a+t+1) 0 = weightSum m p (j+1) :=
        ih (j+1) (by omega) (h.step (by have := mem_range.mp ht; omega))
      rw [sum_congr rfl hh,ih j (by omega) ((h.step le_rfl).fewer (by omega : j ≤ j+1))]
      simp only [sum_const,card_range,nsmul_eq_mul,weightSum]

theorem tier_pos (m : Model Z) (hp : 1 ≤ p) (h : Room p R n i a) (hs : s ≤ 2*R) :
    0 < tier m p n i a s := by
  have hr : (range p).Nonempty := ⟨0,mem_range.mpr hp⟩
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    match i with
    | 0 =>
      rw [tier_zero m p n a s h.le]
      exact_mod_cast Nat.choose_pos (hs.trans (h.reserve hp))
    | 1 =>
      rw [tier_one,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
      apply add_pos_of_pos_of_nonneg _ (mul_nonneg m.hb
        (ih 0 (by decide) (h.fewer (by decide : 0 ≤ 1))).le)
      apply sum_pos _ hr
      intro t ht
      exact ih 0 (by decide) (h.step (by have := mem_range.mp ht; omega))
    | j+2 =>
      rw [tier_two,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
      apply add_pos_of_pos_of_nonneg _ (mul_nonneg m.hz
        (ih j (by omega) ((h.step le_rfl).fewer (by omega : j ≤ j+1))).le)
      apply sum_pos _ hr
      intro t ht
      exact ih (j+1) (by omega) (h.step (by have := mem_range.mp ht; omega))

end Patterns.Weighted.AxisFlow
