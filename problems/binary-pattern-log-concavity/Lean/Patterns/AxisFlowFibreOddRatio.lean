import Patterns.AxisFlowFibreAdjacent

/-!
# The odd length comparison

Move the degree up to its largest possible value, then
split off excess one. The two resulting differences have
nonnegative coefficients after translating the variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem odd_last {h : ℕ} (hi : 2 ≤ i) (hh : 1 ≤ h) :
    let E := 2*((i:ℝ)+1)+h
    6*E*(E+1)*h ≤ ((i:ℝ)+1)*(E+h)^2*(h+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  dsimp
  rcases eq_or_lt_of_le hh with h1 | h2
  · subst h
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h by omega)
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity

theorem odd_ratio {h : ℕ} (hi : 2 ≤ i) (hh : 1 ≤ h) (hs : s ≤ 2*i+2) :
    let D := (s:ℝ)+h
    6*D*(D+1)*h ≤ ((i:ℝ)+1)*(D+h)^2*(h+1) := by
  let D := (s:ℝ)+h
  let E := 2*((i:ℝ)+1)+h
  have he : D ≤ E := by
    have h' : (s:ℝ) ≤ 2*i+2 := by exact_mod_cast hs
    unfold D E
    linarith
  have ha : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hd : 0 ≤ D := by unfold D; positivity
  have hc : 0 < E := by unfold E; positivity
  have hb : D*(D+1)*(E+h)^2 ≤ E*(E+1)*(D+h)^2 := by
    rw [← sub_nonneg,show E*(E+1)*(D+h)^2-D*(D+1)*(E+h)^2 =
        (E-D)*((2*h-1)*D*E+(h:ℝ)^2*(D+E+1)) by ring]
    have hn : 0 ≤ 2*(h:ℝ)-1 := by linarith
    exact mul_nonneg (sub_nonneg.mpr he) (by positivity)
  have ht : 6*E*(E+1)*h ≤ ((i:ℝ)+1)*(E+h)^2*(h+1) := odd_last hi hh
  dsimp only
  change 6*D*(D+1)*h ≤ ((i:ℝ)+1)*(D+h)^2*(h+1)
  apply le_of_mul_le_mul_right _ (show 0 < (E+h)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*(h:ℝ) by positivity),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (D+h))]

end Fibre

end Patterns.Weighted.AxisFlow
