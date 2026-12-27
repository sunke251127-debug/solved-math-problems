import Patterns.AxisFlowTransferCounts

/-!
# The four extra coordinates after removing a left dimer

One free and three bounded coordinates are enough
for both comparisons. Their prefix through t below p
is an exact binomial coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem four_kernel (p s q : ℕ) :
    boxes p (s+1) (q+3) = boxes p 0 3 ⊛ boxes p s q := by
  have he : boxes p 0 0 = reservoir := by
    funext i
    simp [boxes,reservoir]
  change gate p ⊛ gate p ⊛ gate p ⊛ boxes p (s+1) q =
    (gate p ⊛ gate p ⊛ gate p ⊛ boxes p 0 0) ⊛ boxes p s q
  rw [he,boxes_sum,Length.assoc,Length.assoc,Length.assoc]

theorem four_upper (p t : ℕ) : boxes p 0 3 t ≤ (p:ℝ)^3 := by
  have hh : boxes p 0 0 t = 1 := by simp [boxes]
  calc
    _ ≤ p * boxes p 0 2 t := boxes_times p 0 2 t
    _ ≤ p * (p * boxes p 0 1 t) :=
      mul_le_mul_of_nonneg_left (boxes_times p 0 1 t) (by positivity)
    _ ≤ p * (p * (p * boxes p 0 0 t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (boxes_times p 0 0 t) (by positivity)) (by positivity)
    _ = _ := by rw [hh]; ring

theorem four_prefix (ht : t < p) :
    24*(∑ i ∈ range (t+1), boxes p 0 3 i) =
    ((t:ℝ)+1)*(t+2)*(t+3)*(t+4) := by
  rw [← prefix_eval,← boxes_sum,boxes_near ht,show 0+1+3+t=t+4 by omega]
  change 24*placements t 4 = _
  rw [placements_symm t 4]
  have ha : placements 0 t = 1 := by simp [placements]
  have hb (n : ℕ) := placements_next n t
  have h (n : ℕ) : (((n:ℕ):ℝ)+1)*placements (n+1) t =
      (t+(n:ℝ)+1)*placements n t := by rw [hb,add_comm (n:ℝ)]
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  have h₄ := h 3
  norm_num [ha] at h₁ h₂ h₃ h₄
  linear_combination ((t:ℝ)+2)*(t+3)*(t+4)*h₁ + (t+3)*(t+4)*h₂ +
    2*(t+4)*h₃ + 6*h₄

end Patterns.Weighted.AxisFlow
