import Patterns.AxisFlowSepBase

/-!
# The squared placement factor in the separated descent

After removing b double tiles, the count of placements improves the
error term by a factor of at least (b + 1) squared.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ApartRows.descend_many (h : ApartRows m p) (hp : 2 ≤ p) (c b j n : ℕ) :
    (m.z^b)^2 * det m p (c+2*b) j (n-b*p) ≤ det m p c (j+2*b) n := by
  induction b generalizing c n with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ 2 b,← Nat.add_assoc j,show c+(2*b+2)=c+2+2*b by omega,
      Nat.succ_mul b p,show n-(b*p+p)=n-p-b*p by omega,
      show m.z^(b+1)=m.z*m.z^b by rw [pow_succ'],mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (c+2) (n-p)) (sq_nonneg _)).trans
      (h.descend hp c (j+2*b) n)

theorem ApartRows.replace_many (hp : 3 ≤ p) (h : ApartRows m p) (hj : j ≤ 1) (c b n : ℕ) :
    -(m.z*tiles m p c (j+1+2*b) n^2) ≤
      ((b:ℝ)+1)^2*factor p*det m p c (j+2*b) n := by
  have hl : -(m.z*ordinary m p (c+2*b) j (n-b*p)^2) ≤
      factor p*det m p (c+2*b) j (n-b*p) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact h.replace_one hp _ _
    · exact h.replace_two hp _ _
  have hd := h.descend_many (by omega) c b j n
  have he := ordinary_lower m p c b j n
  have hn : 0 ≤ m.z^b*((b:ℝ)+1)*ordinary m p (c+2*b) j (n-b*p) :=
    mul_nonneg (mul_nonneg (pow_nonneg m.hz b) (by positivity)) (ordinary_nn _ _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2) m.hz,
    mul_le_mul_of_nonneg_left hl (sq_nonneg (m.z^b*((b:ℝ)+1))),
    mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg ((b:ℝ)+1)) (factor_pos hp).le)]

end Patterns.Weighted.AxisFlow
