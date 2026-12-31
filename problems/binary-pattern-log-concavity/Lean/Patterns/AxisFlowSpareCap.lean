import Patterns.AxisFlowPathLineRemainder

/-!
# One capped slot before the replacement

At width at least four, two ordinary steps replace a double tile in ten ways. Even when one unit of length is reserved for a capped slot, at least four ways remain.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Spare

theorem replace_ten (hp : 4 ≤ p) (n : ℕ) :
    10*domino p n ≤ (step p ⊛ step p) n := by
  have hw : (4:ℝ) ≤ p := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right (by linarith : 10 ≤ 6*(p:ℝ)-14)
    (domino_nn p n)).trans (replacement p (by omega) n)

theorem before (hp : 4 ≤ p) (n : ℕ) :
    4*domino p n ≤ (step p ⊛ step p) (n-1) := by
  rcases lt_or_ge n (p+2) with hn|hn
  · rw [domino_at,show n-p-1=0 by omega,Nat.cast_zero,mul_zero]
    exact (step_kernel p).product (step_kernel p) |>.nn _
  rcases hn.eq_or_lt with he|he
  · subst n
    rw [domino_at,show p+2-p-1=1 by omega,show p+2-1=p+1 by omega,
      pair_low _ _ (by omega),unit_choose,Nat.cast_one,mul_one]
    exact_mod_cast (show 4 ≤ p.choose 3 from
      (show 4 ≤ Nat.choose 4 3 by decide).trans (Nat.choose_le_choose 3 hp))
  apply le_trans _ (replace_ten hp (n-1))
  rw [domino_at,domino_at]
  exact_mod_cast (show 4*(n-p-1) ≤ 10*(n-1-p-1) by omega)

theorem capped_four (hp : 4 ≤ p) (n : ℕ) :
    4*domino p n ≤ (capped p ⊛ step p ⊛ step p) n := by
  rcases n with _|n
  · rw [domino_at,show 0-p-1=0 by omega,Nat.cast_zero,mul_zero]
    exact convolve_nn (capped_kernel p).nn ((step_kernel p).product (step_kernel p)).nn _
  apply (before hp (n+1)).trans
  have ha := (capped_kernel p).nn
  have hb := ((step_kernel p).product (step_kernel p)).nn
  have hh := single_le_sum (f:=fun i => capped p i * (step p ⊛ step p) (n+1-i))
    (fun i _ => mul_nonneg (ha i) (hb _)) (show 1 ∈ range (n+1+1) by simp)
  simp only [show capped p 1=1 from if_pos (show 1 ≤ 1 ∧ 1 ≤ p by omega),one_mul] at hh
  exact hh

end Spare

end Patterns.Weighted.AxisFlow
