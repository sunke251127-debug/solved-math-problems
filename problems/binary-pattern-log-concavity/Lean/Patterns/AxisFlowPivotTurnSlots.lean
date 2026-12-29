import Patterns.AxisFlowPivotLimitPay

/-!
# Extra room in the reverse estimate

Retaining the factor k+2 in the numerator when the smaller index
vanishes gives enough room for the length correction. For positive
smaller indices the additional slot is enough.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_turn_zero (hd : 1 ≤ d) (q : ℕ) :
    15*((q:ℝ)+2)*(q+2*d+2) ≤ 20*((q:ℝ)+d+1)*(q+1+2*d) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem five_turn_pos (hd : 1 ≤ d) (hj : 1 ≤ j) (q : ℕ) :
    15*((q:ℝ)+2)*(q+2*d+j+3) ≤ 20*((q:ℝ)+d+j+1)*(q+1+2*d) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem five_turn_slots (hd : 1 ≤ d) (hm : m=q+d+j) (hk : k ≤ q+2*(d+j)+1) :
    15*((q:ℝ)+2)*((k:ℝ)+2-j)*(k+1) ≤ 20*((m:ℝ)+1)*(q+1+2*d)*(k+2) := by
  have he : (k:ℝ) ≤ q+2*((d:ℝ)+j)+1 := by exact_mod_cast hk
  rw [hm,Nat.cast_add,Nat.cast_add]
  cases j with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero]
    rw [mul_right_comm _ ((k:ℝ)+2)]
    rw [Nat.cast_zero] at he
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [five_turn_zero hd q,
      mul_le_mul_of_nonneg_left he (show 0 ≤ (q:ℝ)+2 by positivity)]
  | succ j =>
    have hh := five_turn_pos hd (by omega : 1 ≤ j+1) q
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right he (show 0 ≤ ((q:ℝ)+2)*(k+1) by positivity),
      show 0 ≤ ((q:ℝ)+d+((j+1:ℕ):ℝ)+1)*(q+1+2*d) by positivity]

end Patterns.Weighted.AxisFlow
