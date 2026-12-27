import Patterns.AxisFlowGrowthPower

/-!
# A power bound for any initial segment of growth steps

Replace every denominator by the final slack.
The resulting geometric growth bound holds even
if the initial slack vanishes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem Floor.power (hf : Floor L f) (h : 0 ≤ L) (hf' : ∀ i, 0 ≤ f i)
    (hn : 0 < n) (hd : t+d ≤ n) : (1+L/n)^d*f t ≤ f (t+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hu : ((t+d:ℕ):ℝ)+1 ≤ n := by exact_mod_cast hd
    have hh := div_le_div_of_nonneg_left h (show 0 < ((t+d:ℕ):ℝ)+1 by positivity) hu
    have ht : (1+L/(((t+d:ℕ):ℝ)+1))*f (t+d) ≤ f (t+d+1) := by
      rw [add_mul,one_mul,div_mul_eq_mul_div,add_comm (f (t+d)),← le_sub_iff_add_le,
        div_le_iff₀ (by positivity)]
      linarith only [hf (t+d)]
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) (hf' _)).trans ht)

theorem box_power (p q : ℕ) (hn : 0 < n) (hd : t+d ≤ n) :
    (1+(s:ℝ)/n)^d*boxes p s q t ≤ boxes p s q (t+d) :=
  (boxes_bottom p s q).power (by positivity) (boxes_nn _ _ _) hn hd

theorem free_growth (hp : 32 ≤ p) (ht : 15*(t+p) ≤ 4*p*s) :
    (2+20/9*(p*((s:ℝ)/(t+p)))^2)*boxes p s 0 t ≤ boxes p s 0 (t+p) := by
  have hp' : 0 < p := by omega
  have hh : 15*((t:ℝ)+p) ≤ 4*p*s := by exact_mod_cast ht
  have hl : 15/4 ≤ p*((s:ℝ)/(t+p)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hh]
  have hu := growth_square hp hl
  rw [show (p:ℝ)*(s/(t+p))/p=s/((t:ℝ)+p) by field_simp] at hu
  have hv := box_power (s:=s) p 0 (by omega : 0 < t+p) (le_rfl : t+p ≤ t+p)
  rw [Nat.cast_add] at hv
  exact le_trans (mul_le_mul_of_nonneg_right hu (boxes_nn _ _ _ _)) hv

end Patterns.Weighted.AxisFlow
