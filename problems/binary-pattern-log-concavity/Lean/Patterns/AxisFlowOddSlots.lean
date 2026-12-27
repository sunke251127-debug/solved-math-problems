import Patterns.AxisFlowSurvive

/-!
# A uniform lower bound at an odd number of slots

After removing b pairs the only possible loss comes from a
single double tile. With zero pairs one may still use the
same comparison. No leading-coefficient limit is taken.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p : ℕ}

theorem one_slot (h : RegularPairs p m.z) (hp : 2 ≤ p) (c n : ℕ) :
    -(m.z*ordinary m p c 0 n^2) ≤ det m p c 0 n := by
  have hh := peak (tile_order h c 0) (step_kernel p).nn n
  have ha := mul_le_mul_of_nonneg_right (with_step m p c 0 n) (tiles_nn m p c 1 n)
  have hu : Smooth (tiles m p c 0) := free_smooth c
  have hb := double_bound hp hu n
  have he : tiles m p c 2 n = (step p ⊛ tiles m p c 1) n +
      m.z * (domino p ⊛ tiles m p c 0) n := by
    change tiles m p c (0+2) n = _
    rw [recurrence m p c 0 n,ordinary,double_shift]
  rw [det,he,ordinary]
  linarith only [hh,ha,mul_le_mul_of_nonneg_left hb m.hz]

theorem odd_loss (h : RegularPairs p m.z) (hp : 2 ≤ p) (c b n : ℕ) :
    -(m.z*tiles m p c (0+1+2*b) n^2) ≤
      ((b:ℝ)+1)^2*det m p c (0+2*b) n := by
  have hl := (mul_le_mul_of_nonneg_left (one_slot h hp (c+2*b) (n-b*p))
    (sq_nonneg (m.z^b))).trans (descend_many h c b 0 n)
  have he := ordinary_lower m p c b 0 n
  have hn : 0 ≤ m.z^b*((b:ℝ)+1)*ordinary m p (c+2*b) 0 (n-b*p) :=
    mul_nonneg (mul_nonneg (pow_nonneg m.hz b) (by positivity)) (ordinary_nn _ _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2) m.hz,
    mul_le_mul_of_nonneg_left hl (sq_nonneg ((b:ℝ)+1))]

theorem odd_bound (h : RegularPairs p m.z) (hp : 2 ≤ p) (c b k n : ℕ)
    (hk : 4 ≤ k) (hr : k ≤ 2*b+1) :
    -(2/3*m.z*tiles m p c (2*b+1) n^2) ≤ ((k:ℝ)+1)*det m p c (2*b) n := by
  have hu : 3*((k:ℝ)+1) ≤ 2*((b:ℝ)+1)^2 := by
    have h₁ : (k:ℝ) ≤ 2*b+1 := by exact_mod_cast hr
    have h₂ : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    nlinarith [sq_nonneg ((b:ℝ)-2)]
  have hi := odd_loss h hp c b n
  simp only [zero_add,show 1+2*b=2*b+1 by omega] at hi
  apply le_of_mul_le_mul_left _ (show 0 < ((b:ℝ)+1)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hu (mul_nonneg m.hz (sq_nonneg (tiles m p c (2*b+1) n)))]

end Patterns.Weighted.AxisFlow
