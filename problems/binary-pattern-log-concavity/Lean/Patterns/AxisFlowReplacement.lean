import Patterns.AxisFlowPenalty
import Patterns.AxisFlowThreshold

/-!
# Lower bounds for the final one or two slots

Replacing a double tile by two ordinary tiles preserves
the length and gives a factor 6p − 14. The estimates apply
to every nonnegative activity with regular slot pairs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {F : Coeffs} {p : ℕ}

def factor (p : ℕ) : ℝ := 6*p-14

theorem factor_pos (hp : 3 ≤ p) : 0 < factor p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold factor
  linarith

theorem replace_square (hp : 3 ≤ p) (hf : Smooth F) (n : ℕ) :
    factor p * (F n*(domino p ⊛ F) n) ≤ (step p ⊛ F) n^2 := by
  have hl : ∀ i, (factor p • domino p) i ≤ (step p ⊛ step p) i :=
    replacement p hp
  have hh := mono_conv hl hf.nn n
  rw [scale_product,Pi.smul_apply,smul_eq_mul,Length.assoc] at hh
  rw [mul_left_comm,sq]
  exact (mul_le_mul_of_nonneg_left hh (hf.nn n)).trans
    (peak (hf.extend (step_kernel _).nn) (step_kernel _).nn n)

theorem replace_one (hp : 3 ≤ p) (h : RegularPairs p m.z) (c n : ℕ) :
    -(m.z*ordinary m p c 0 n^2) ≤ factor p*det m p c 0 n := by
  have hh := peak (tile_order h c 0) (step_kernel p).nn n
  have ha := mul_le_mul_of_nonneg_right (with_step m p c 0 n) (tiles_nn m p c 1 n)
  have hu : Smooth (tiles m p c 0) := free_smooth c
  have hb := replace_square hp hu n
  have he : tiles m p c 2 n = (step p ⊛ tiles m p c 1) n +
      m.z * (domino p ⊛ tiles m p c 0) n := by
    change tiles m p c (0+2) n = _
    rw [recurrence m p c 0 n,ordinary,double_shift]
  have ht := (factor_pos hp).le
  rw [det,he,ordinary]
  linarith only [mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_left ha ht,
    mul_le_mul_of_nonneg_left hb m.hz]

theorem replace_boundary (hp : 3 ≤ p) (m : Model Z) (c n : ℕ) :
    factor p * penalty m p c n ≤ ordinary m p c 1 n^2 := by
  apply le_trans _ (replace_square hp (first_smooth m p c) n)
  apply mul_le_mul_of_nonneg_left _ (factor_pos hp).le
  rw [penalty,mul_comm m.boundary,mul_assoc,double_front]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (convolve_nn (step_kernel p).nn (double_nn p c) _)) (tiles_nn m p c _ _)

theorem replace_two (hp : 3 ≤ p) (h : RegularPairs p m.z) (c n : ℕ) :
    -(m.z*ordinary m p c 1 n^2) ≤ factor p*det m p c 1 n := by
  have ht := (factor_pos hp).le
  linarith only [mul_le_mul_of_nonneg_left (two_slots h c n) ht,
    mul_le_mul_of_nonneg_left (replace_boundary hp m c n) m.hz,
    mul_nonneg ht (sq_nonneg (m.z*lastDouble p c n))]

end Patterns.Weighted.AxisFlow
