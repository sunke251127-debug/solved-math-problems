import Patterns.DimerReserve

/-! Cost of adding a second row. The bound keeps the actual
weight z and works even when the second coefficient vanishes. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {s n : ℕ} {X Y : Coeffs} {q z : ℝ}

theorem prefix_average (ho : Precedes X Y) (n : ℕ) :
    X n*(unitPart ⊛ Y) n ≤ (unitPart ⊛ X) n*Y n := by
  simp only [convolve,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm,mul_assoc (unitPart i)]
  exact mul_le_mul_of_nonneg_left (ho (n-i) n (Nat.sub_le _ _)) (unit_kernel.nn i)

theorem shifted_bound (hf : Free s X) (hs : 1 ≤ s) (hy : ∀ i, 0 ≤ Y i)
    (ho : Precedes X (delay Y 1)) (hy0 : Y 0=0) (hn : 0 < X n) :
    (s:ℝ)*(unitPart ⊛ Y) n ≤ (available s X n+1)*Y n := by
  have ht := prefix_average ho (n+1)
  rw [Length.comm (unitPart) (delay Y 1),delay_product _ _ _ hy0,Length.comm Y unitPart,
    delay,delay,Nat.add_sub_cancel] at ht
  have hh := hn.trans_le (hf.monotone hs (Nat.le_succ n))
  have hg := hf.growth hs (Nat.le_succ n) hn
  rw [Nat.cast_succ,add_sub_cancel_left] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (hy n))
  rw [available,div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) s)]

theorem mixture (hf : Free s X) (hs : 1 ≤ s) (hy : ∀ i, 0 ≤ Y i)
    (ho : Precedes X (delay Y 1)) (hy0 : Y 0=0) (hn : 0 < X n)
    (hq : 0 < q) (hz : 0 ≤ z) (he : q*Y n ≤ X n) :
    available s (X+z • Y) n ≤ available s X n+z/(q+z) := by
  have ht := shifted_bound hf hs hy ho hy0 hn
  have hw : 0 < X n+z*Y n := add_pos_of_pos_of_nonneg hn (mul_nonneg hz (hy n))
  have hu : available s X n*X n=(s:ℝ)*(unitPart ⊛ X) n := div_mul_cancel₀ _ hn.ne'
  rw [available,Length.add_right,right_scale]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [div_le_iff₀ hw,add_mul (available s X n) (z/_),div_mul_eq_mul_div]
  have hq' : z*Y n ≤ z*(X n+z*Y n)/(q+z) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he hz]
  linarith only [hu,hq',mul_le_mul_of_nonneg_left ht hz]

end Patterns.Weighted.Dimer
