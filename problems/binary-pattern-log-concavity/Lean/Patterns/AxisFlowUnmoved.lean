import Patterns.AxisFlowBoxShift

/-!
# Two component bounds in a product of neighbor counts

Write X=t and Y=v+2 for the two central slacks. If
Y is at most h times X+1, the product can be compared
without changing the number of dimers on either side.
The binomial tiling multiplicities are still separate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem small_right (p s q t : ℕ) :
    ((s:ℝ)+1)^2*boxes p (s+1) (q+1) t ≤
      ((t:ℝ)+2)^2*boxes p s q (t+2) ∧
    ((s:ℝ)+1)*boxes p (s+1) (q+1) t ≤
      (p:ℝ)*(t+1)*boxes p s q (t+2) := by
  obtain ⟨hl,hu⟩ := right_component p s q t
  have h₁ := boxes_nn p (s+1) (q+1) t
  have h₂ := boxes_nn p s q (t+2)
  constructor
  · linarith! only [hl,mul_nonneg (show 0 ≤ (s:ℝ)+1 by positivity) h₁,
      mul_nonneg (show 0 ≤ (t:ℝ)+2 by positivity) h₂]
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+2 by positivity)
  linarith! only [hu,mul_nonneg (show 0 ≤ ((s:ℝ)+1)*s by positivity) h₁]

theorem small_left (hp : 1 ≤ p) (hq : q ≤ s+2) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*boxes p s q (t+2) ≤
    4*(((s:ℝ)+2)^2+((s:ℝ)+2)*t/p)*boxes p (s+1) (q+1) t := by
  have hh : (q:ℝ) ≤ s+2 := by exact_mod_cast hq
  have hl : ((s:ℝ)+q+1)*(s+q+2) ≤ 4*((s:ℝ)+2)^2 := by
    nlinarith only [hh,mul_nonneg (show 0 ≤ 2*((s:ℝ)+2)-(s+q+2) by linarith)
      (show 0 ≤ 2*((s:ℝ)+2)+(s+q+2) by positivity), Nat.cast_nonneg (α:=ℝ) s,
      Nat.cast_nonneg (α:=ℝ) q]
  apply le_trans (left_component hp s q t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  apply le_trans (mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+t/((p:ℝ)*(s+2)) by positivity))
  apply le_of_eq
  field_simp
  <;> ring

theorem fixed_box_product (hp : 1 ≤ p) (hq : q ≤ s+2) {h : ℝ}
    (hy : (v:ℝ)+2 ≤ h*(t+1)) (w : ℕ) :
    boxes p s q (t+2)*boxes p (s+2) (w+1) v ≤
    4*(h^2+h)*(boxes p (s+1) (q+1) t * boxes p (s+1) w (v+2)) := by
  let B := boxes p (s+2) (w+1) v
  let C := boxes p (s+1) (q+1) t
  let D := boxes p (s+1) w (v+2)
  have hb : 0 ≤ B := boxes_nn _ _ _ _
  have hc : 0 ≤ C := boxes_nn _ _ _ _
  have hd : 0 ≤ D := boxes_nn _ _ _ _
  obtain ⟨h₁,h₂⟩ := small_right p (s+1) w v
  rw [Nat.cast_succ,show (s:ℝ)+1+1=s+2 by ring] at h₁ h₂
  have h₃ : ((s:ℝ)+2)^2*B ≤ h^2*(t+1)^2*D := by
    apply le_trans h₁
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy _) hd
  have h₄ : ((s:ℝ)+2)*t/p * B ≤ h*(t+1)^2*D := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have ht : (t:ℝ)*(v+1) ≤ h*(t+1)^2 := by
      rw [sq,← mul_assoc]
      rw [mul_comm (t:ℝ)]
      exact mul_le_mul (by linarith) (by linarith) (by positivity)
        (le_trans (by positivity) hy)
    linarith! only [mul_le_mul_of_nonneg_right ht (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hd),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) t)]
  have h₅ := mul_le_mul_of_nonneg_right (small_left hp hq t) hb
  have ha := boxes_nn p s q (t+2)
  apply le_of_mul_le_mul_left _ (show 0 < ((t:ℝ)+1)^2 by positivity)
  dsimp only [B,C,D] at h₃ h₄ h₅ hb hc
  linarith! only [h₅,mul_le_mul_of_nonneg_right h₃ hc,mul_le_mul_of_nonneg_right h₄ hc,
    mul_nonneg (show 0 ≤ (t:ℝ)+1 by positivity) (mul_nonneg ha hb)]

end Patterns.Weighted.AxisFlow
