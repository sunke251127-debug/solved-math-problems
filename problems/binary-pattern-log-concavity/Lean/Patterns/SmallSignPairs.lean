import Patterns.SmallSignShift

/-!
# Four comparisons with a common denominator

The upper bounds use the same scale throughout. The two mixed
products retain one and three units of the factor t+1 respectively.
These savings hold for every positive index, even when p is large.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign

variable {p t i j : ℤ}

def scale (s : ℕ) (t : ℤ) := (order s+1)*((t:ℝ)+1)

theorem scale_pos (s : ℕ) (ht : 0 ≤ t) : 0 < scale s t := by
  have ho := order_pos s
  have : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold scale
  positivity

theorem both (s : ℕ) (_hp : 1 ≤ p) (ht : p < t)
    (hi : 1 ≤ i) (hi' : i ≤ p) (hj : 0 ≤ j) :
    scale s t * (Y s t i*Z s t p j) ≤
      order s*(t:ℝ)*(X s t p*X s t (i+j)) := by
  have h : 0 ≤ (t:ℝ) := by exact_mod_cast (show 0 ≤ t by omega)
  have h₁ : 0 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : (i:ℝ) ≤ p := by exact_mod_cast hi'
  have h₃ : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  apply slot s ht hi' hj h
  linarith only [h₁,h₂,h₃,mul_nonneg h h₁,mul_nonneg h (sub_nonneg.mpr h₂)]

theorem first (s : ℕ) (hp : 1 ≤ p) (ht : p < t)
    (hi : 1 ≤ i) (hi' : i ≤ p) :
    scale s t * (Y s t i*Z s t p 0) ≤
      order s*(t:ℝ)*(X s t p*X s t i) := by
  simpa only [add_zero] using both s hp ht hi hi' (le_refl (0:ℤ))

theorem second (s : ℕ) (hp : 1 ≤ p) (ht : p < t) (hi : 1 ≤ i) :
    scale s t * (Y s t 0*Z s t p i) ≤
      order s*((t:ℝ)-2)*(X s t p*X s t i) := by
  have h : 2 ≤ (t:ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
  have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₂ : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have he := slot s ht (show (0:ℤ) ≤ p by omega) (show 0 ≤ i by omega)
    (sub_nonneg.mpr h) (by
      rw [Int.cast_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  rwa [zero_add] at he

theorem corner (s : ℕ) (hp : 1 ≤ p) (ht : p < t) :
    scale s t * (Y s t 0*Z s t p 0) ≤
      order s*((t:ℝ)-p)*(X s t p*X s t 0) := by
  have h : (p:ℝ) ≤ t := by exact_mod_cast ht.le
  have he := slot s ht (show (0:ℤ) ≤ p by omega) (le_refl (0:ℤ))
    (sub_nonneg.mpr h) (by simp)
  rwa [zero_add] at he

end Patterns.Weighted.SmallSign
