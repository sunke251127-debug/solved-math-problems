import Patterns.AxisFlowUlcShift

/-!
# Preserving the exact dependence on the number of free coordinates

Keep the full first-moment saving instead of rounding it to 5/16.
This gives a shift factor at every s ≥ 4, with strictly positive
denominators.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitSave (s : ℕ) : ℝ := 28/75*((s:ℝ)-1)/s

def hitSlope (s : ℕ) : ℝ := 224*((s:ℝ)-1)/(149*(s:ℝ)-224)

def sharpCost (s : ℕ) : ℝ := 1+hitSlope s/((s:ℝ)-2)

theorem hit_save_spec (hs : 4 ≤ s) :
    1 < 8*hitSave s ∧ 0 < hitSlope s ∧ hitSlope s*(8*hitSave s-1) = 8*hitSave s := by
  have he : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hn : 0 < (s:ℝ) := by linarith
  have hk : 0 < 149*(s:ℝ)-224 := by linarith
  have hm : 0 < (s:ℝ)-1 := by linarith
  unfold hitSave hitSlope
  refine ⟨?_,by positivity,?_⟩
  · rw [← mul_div_assoc,lt_div_iff₀ hn]
    linarith
  rw [div_mul_eq_mul_div,div_eq_iff hk.ne']
  field_simp
  <;> ring

theorem sharp_cost_range (hs : 4 ≤ s) : 0 ≤ sharpCost s ∧ sharpCost s ≤ 2 := by
  have he : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hn : 0 < (s:ℝ)-2 := by linarith
  have hk : 0 < 149*(s:ℝ)-224 := by linarith
  have hm := (hit_save_spec hs).2.1
  unfold sharpCost
  refine ⟨by positivity,?_⟩
  have hl : hitSlope s ≤ 2 := by
    rw [hitSlope,div_le_iff₀ hk]
    linarith
  have hh : hitSlope s/((s:ℝ)-2) ≤ 1 := (div_le_one hn).mpr (by linarith)
  linarith

end Patterns.Weighted.AxisFlow
