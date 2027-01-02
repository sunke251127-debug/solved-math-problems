import Patterns.AxisFlowBiBalanced

/-!
# Adding arbitrary free legs

A weak length minor continues to give the separated order after adding
the same number of free parts to both rows. The common factor may be empty.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem along_point : along Conv.point = 1 := by
  apply PowerSeries.ext
  intro n
  rw [along,PowerSeries.coeff_mk,Conv.point,PowerSeries.coeff_one]
  split <;> simp

theorem up_point : up Conv.point = 1 := by
  rw [up,← map_one (PowerSeries.C : PowerSeries ℝ →+* Series)]
  apply congrArg PowerSeries.C
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk,Conv.point,PowerSeries.coeff_one]

theorem diagonal_point : diagonal Conv.point = 1 := by
  rw [diagonal,along_point,up_point,one_mul]

theorem stable_smooth (hf : Smooth f) : Stable (diagonal f) := by
  rcases hf with rfl|hf
  · change Stable (diagonal Conv.point)
    rw [diagonal_point]
    exact Stable.one
  exact stable_diagonal hf

theorem apart_after (h : Weak (minor f g)) {u : Coeffs} (hu : Smooth u) : Apart (u ⊛ f) (u ⊛ g) := by
  apply apart_of_minor
  rw [minor_common]
  exact h.mul (stable_smooth hu)

theorem apart_rows {Z : ℝ} {m : Model Z}
    (h : ∀ i : ℕ, Weak (minor (tiles m p 0 i) (tiles m p 0 (i+1)))) :
    ApartRows m p := by
  intro c i
  have he (j : ℕ) : tiles m p c j = parts unitPart c ⊛ tiles m p 0 j := by
    induction c with
    | zero => rw [Length.comm,identity_right]
    | succ c ih =>
      rw [← Dimer.extra,ih,parts,Length.assoc]
  rw [he,he (i+1)]
  exact apart_after (h i) (free_smooth c)

end Bi

end Patterns.Weighted.AxisFlow
