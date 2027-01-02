import Mathlib.Data.Nat.Choose.Vandermonde
import Patterns.AxisFlowShortDecay

/-!
# Two sites for one dimer

Use one term in Vandermonde's identity to pay for
the two missing positions. Reserving a quarter of
the width still leaves three quarters for decay.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem pair_choose (m t d : ℕ) (hd : 2 ≤ d) :
    t.choose 2 * m.choose (d-2) ≤ (t+m).choose d := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ × ℕ => t.choose ij.1*m.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (2,d-2) ∈ antidiagonal d from
      mem_antidiagonal.mpr (by dsimp; omega))

theorem pair_shift (ht : t ≤ p) (hd : 2 ≤ d) (n a : ℕ) :
    (t.choose 2:ℝ) * shifted n (d-2) (a+p) ≤ shifted n d (a+(p-t)) := by
  by_cases ha : a+p ≤ n
  · rw [shifted,if_pos ha,shifted,if_pos (by omega : a+(p-t) ≤ n),
      show n-(a+(p-t))=t+(n-(a+p)) by omega]
    exact_mod_cast pair_choose (n-(a+p)) t d hd
  rw [shifted,if_neg ha,mul_zero]
  exact LongPattern.shift_nonnegative _ _ _

theorem quarter_choose (hp : 55 ≤ p) : (p:ℝ)^2 ≤ 40*↑((p/4).choose 2) := by
  let t := p/4
  have ht : 13 ≤ t := by dsimp [t]; omega
  have he : 13*(p:ℝ) ≤ 55*(t:ℝ) := by
    exact_mod_cast (show 13*p ≤ 55*t by dsimp [t]; omega)
  have hl : (13:ℝ) ≤ t := by exact_mod_cast ht
  have hc : (t.choose 2:ℝ)*2=(t:ℝ)*↑(t-1:ℕ) := by
    exact_mod_cast (show t.choose 2*2=t*(t-1) by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq t 1)
  rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at hc
  have hw := mul_self_le_mul_self (by positivity) he
  change (p:ℝ)^2 ≤ 40*↑(t.choose 2)
  nlinarith only [hw,hc,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) t),
    sq_nonneg (t:ℝ)]

end Patterns.Weighted.AxisFlow
