import Patterns.AxisFlowSepDescent

/-!
# The last two slots of the separated descent

At the last slot the first ordinary comparison is still valid.
The two-slot case keeps the nonnegative square from the double tile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ApartRows.two_slots (h : ApartRows m p) (c n : ℕ) :
    m.z*(m.z*lastDouble p c n^2-penalty m p c n) ≤ det m p c 1 n := by
  apply le_trans _ (h.first_step c 0 n)
  have ht := peak (edge_before m p c) (step_kernel p).nn n
  apply mul_le_mul_of_nonneg_left _ m.hz
  change _ ≤ tiles m p c 2 n * lastDouble p c n -
    tiles m p c 1 n * (domino p ⊛ tiles m p c 1) n
  rw [last_forward,double_front,penalty,ordinary,lastDouble]
  linarith only [ht]

theorem ApartRows.replace_one (hp : 3 ≤ p) (h : ApartRows m p) (c n : ℕ) :
    -(m.z*ordinary m p c 0 n^2) ≤ factor p*det m p c 0 n := by
  have hh := (h c 0).step_peak p n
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

theorem ApartRows.replace_two (hp : 3 ≤ p) (h : ApartRows m p) (c n : ℕ) :
    -(m.z*ordinary m p c 1 n^2) ≤ factor p*det m p c 1 n := by
  have ht := (factor_pos hp).le
  linarith only [mul_le_mul_of_nonneg_left (h.two_slots c n) ht,
    mul_le_mul_of_nonneg_left (replace_boundary hp m c n) m.hz,
    mul_nonneg ht (sq_nonneg (m.z*lastDouble p c n))]

end Patterns.Weighted.AxisFlow
