import Patterns.AxisFlowUlcOdds

/-!
# Comparing two different boundary odds

The upper estimate pays at most twice the multiplicative factor
in the prefix bound. Only the number of gates at the later length
is constrained. The other length and the other gate count are free.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem odds_compare (hp : 1 ≤ p) (ht : t ≤ n) (s q w : ℕ) :
    hitOdds p s q n ≤ 2*(((s:ℝ)+q+1)/(s+1:ℝ))*hitOdds p s w t := by
  have hl := (odds_floor hp s w t).1
  have hr := (odds_floor hp s w t).2
  have hh : ((s:ℝ)+1)/(n+1:ℝ) ≤ ((s:ℝ)+1)/(t+1:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add (Nat.cast_le.mpr ht) le_rfl)
  apply (odds_ceiling hp s q n).trans
  rw [mul_assoc 2,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hl,hr,hh]

theorem odds_four (hp : 1 ≤ p) (ht : t ≤ n) (hq : q ≤ s+1) (w : ℕ) :
    hitOdds p s q n ≤ 4*hitOdds p s w t := by
  apply (odds_compare hp ht s q w).trans
  apply mul_le_mul_of_nonneg_right _ (odds_nonneg _ _ _ _)
  have he : (q:ℝ) ≤ s+1 := by exact_mod_cast hq
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he]

theorem odds_three (hp : 1 ≤ p) (ht : t ≤ n) (hs : 5 ≤ s) :
    hitOdds p s 3 n ≤ 3*hitOdds p s 1 t := by
  apply (odds_compare hp ht s 3 1).trans
  apply mul_le_mul_of_nonneg_right _ (odds_nonneg _ _ _ _)
  have he : (5:ℝ) ≤ s := by exact_mod_cast hs
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [he]

end Patterns.Weighted.AxisFlow
