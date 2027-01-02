import Patterns.AxisFlowFour

/-!
# Lower bounds for two prefixes of the extra coordinates

At the full available delay p−4 the prefix contains
at least 37 p⁴ / 1000 choices. A shorter prefix leaves
most of the delay available for growth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem four_keep {a b c d : ℝ} (ht : t < p)
    (ha : a*(p:ℝ) ≤ t+1) (hb : b*(p:ℝ) ≤ t+2)
    (hc : c*(p:ℝ) ≤ t+3) (hd : d*(p:ℝ) ≤ t+4)
    (_ha' : 0 ≤ a) (hb' : 0 ≤ b) (hc' : 0 ≤ c) (hd' : 0 ≤ d) :
    a*b*c*d/24*(p:ℝ)^4 ≤ ∑ i ∈ range (t+1), boxes p 0 3 i := by
  have h₁ := mul_le_mul ha hb (by positivity) (by positivity)
  have h₂ := mul_le_mul hc hd (by positivity) (by positivity)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  linarith only [h₃,four_prefix ht]

theorem four_near (hp : 55 ≤ p) :
    37/1000*(p:ℝ)^4 ≤ ∑ i ∈ range (p-4+1), boxes p 0 3 i := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  refine le_trans ?_ (four_keep (a:=52/55) (b:=53/55) (c:=54/55) (d:=1)
    (by omega : p-4 < p) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  all_goals rw [Nat.cast_sub (by omega : 4 ≤ p),Nat.cast_ofNat]; linarith only [hh]

theorem four_short (hp : 1 ≤ p) :
    1/15000*(p:ℝ)^4 ≤ ∑ i ∈ range (p/5+1), boxes p 0 3 i := by
  have hh : (p:ℝ) ≤ 5*((p/5:ℕ):ℝ)+5 := by
    exact_mod_cast (show p ≤ 5*(p/5)+5 by omega)
  refine le_trans ?_ (four_keep (a:=1/5) (b:=1/5) (c:=1/5) (d:=1/5)
    (by omega : p/5 < p) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  all_goals linarith only [hh]

theorem four_head (p s q t : ℕ) (hd : d ≤ u) :
    (∑ i ∈ range (d+1), boxes p 0 3 i * boxes p s q (t+u-i)) ≤
    boxes p (s+1) (q+3) (t+u) := by
  rw [four_kernel,convolve]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    fun _ _ _ => mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)

theorem four_gain (p s q t : ℕ) (hd : d+v ≤ u) :
    (∑ i ∈ range (d+1), boxes p 0 3 i)*boxes p s q (t+v) ≤
    boxes p (s+1) (q+3) (t+u) := by
  apply le_trans _ (four_head p s q t (by omega : d ≤ u))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (boxes_increasing p s q (by omega)) (boxes_nn _ _ _ _)

end Patterns.Weighted.AxisFlow
