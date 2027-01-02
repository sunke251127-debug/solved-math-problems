import Patterns.AxisFlowFibreFourth

/-!
# Consecutive binomial tests

Use the excess over minimum length as the parameter.
The two equations apply without dividing by a binomial coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem adjacent_choose {h : ℕ} (hn : n=a+1+s+h) :
    ((h:ℝ)+1)*shifted n s a = ((s:ℝ)+h+1)*shifted n s (a+1) ∧
    ((s:ℝ)+h)*shifted n s (a+2) = h*shifted n s (a+1) := by
  have ht := Nat.choose_mul_succ_eq (n-(a+1)) s
  rw [show n-(a+1)+1=n-a by omega,show n-a-s=h+1 by omega] at ht
  unfold shifted
  rw [if_pos (by omega : a ≤ n),if_pos (by omega : a+1 ≤ n)]
  constructor
  · symm
    rw [mul_comm,mul_comm ((h:ℝ)+1)]
    rw [show (s:ℝ)+h+1=((n-a:ℕ):ℝ) by exact_mod_cast (by omega : s+h+1=n-a)]
    exact_mod_cast ht
  · by_cases hp : a+2 ≤ n
    · have hu := Nat.choose_mul_succ_eq (n-(a+2)) s
      rw [show n-(a+2)+1=n-(a+1) by omega,show n-(a+1)-s=h by omega] at hu
      rw [if_pos hp,mul_comm,mul_comm (h:ℝ),
        show (s:ℝ)+h=((n-(a+1):ℕ):ℝ) by exact_mod_cast (by omega : s+h=n-(a+1))]
      exact_mod_cast hu
    · rw [if_neg hp,show h=0 by omega]
      simp

theorem shift_product {h : ℕ} (hn : n=a+1+s+h) :
    ((h:ℝ)+1)*(s+h:ℝ)*(shifted n s a*shifted n s (a+2)) =
    ((s:ℝ)+h+1)*h*shifted n s (a+1)^2 := by
  obtain ⟨hu,hv⟩ := adjacent_choose hn
  calc
    _ = (((h:ℝ)+1)*shifted n s a)*(((s:ℝ)+h)*shifted n s (a+2)) := by ring
    _ = _ := by rw [hu,hv]; ring

end Fibre

end Patterns.Weighted.AxisFlow
