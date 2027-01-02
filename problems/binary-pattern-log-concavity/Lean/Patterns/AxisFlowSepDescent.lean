import Patterns.AxisFlowSepCombine

/-!
# Removing a double tile using only separated comparisons

The ordinary contribution uses shifts of size at least two. The
remaining contribution reduces to the separated crossing at width p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ApartRows.first_step (h : ApartRows m p) (c i n : ℕ) :
    m.z * (tiles m p c (i+2) n * (domino p ⊛ tiles m p c i) n -
      tiles m p c (i+1) n * (domino p ⊛ tiles m p c (i+1)) n) ≤ det m p c (i+1) n := by
  have hh := (h c (i+1)).step_peak p n
  have he (a : ℕ) : tiles m p c (a+2) n =
      (step p ⊛ tiles m p c (a+1)) n + m.z * (domino p ⊛ tiles m p c a) n := by
    rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold det
  linarith only [hh,congrArg (fun x : ℝ => tiles m p c (i+2) n*x) (he i),
    congrArg (fun x : ℝ => tiles m p c (i+1) n*x) (he (i+1))]

theorem ApartRows.descend (h : ApartRows m p) (hp : 2 ≤ p) (c j n : ℕ) :
    m.z^2 * det m p (c+2) j (n-p) ≤ det m p c (j+2) n := by
  apply le_trans _ (h.first_step c (j+1) n)
  have hh := h.cross hp c (j+1) n
  have he (a : ℕ) : tiles m p c (a+2) n =
      (step p ⊛ tiles m p c (a+1)) n + m.z * (domino p ⊛ tiles m p c a) n := by
    rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [det,← double_shift,← double_shift,← double_shift,he (j+1),he j]
  linarith only [mul_le_mul_of_nonneg_left hh m.hz]

end Patterns.Weighted.AxisFlow
