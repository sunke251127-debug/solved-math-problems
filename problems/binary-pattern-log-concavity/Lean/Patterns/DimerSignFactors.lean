import Patterns.DimerSignTranslate

/-!
# The two factors in the reflected tiling comparison

The offset h is zero or one. The ratio of the two lower
indices is then either one or the same ratio as in a diagonal
shift of the tiling weights.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a h i j : ℤ}

def offsetAt (a h i : ℤ) := if h=0 then (1:ℝ) else changeBy a i

def g (a h i : ℤ) :=
  (((a:ℝ)-2*i+1)/((i:ℝ)+h+1)) * offsetAt a h i

theorem offset_eq (hh : h=0 ∨ h=1) (hi : 0 ≤ i) :
    bin (a-i) (i+h) = W a i * offsetAt a h i := by
  rcases hh with rfl|rfl
  · simp [offsetAt,W]
  have hu := W_move a hi
  rw [W,show a+1-(i+1)=a-i by omega] at hu
  rw [offsetAt,if_neg (by decide : (1:ℤ) ≠ 0)]
  exact hu

theorem offset_nonneg (h : ℤ) (hi : 0 ≤ i) (ha : 2*i ≤ a) :
    0 ≤ offsetAt a h i := by
  unfold offsetAt changeBy
  split
  · exact zero_le_one
  have hx : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) (by positivity)

theorem g_nonneg (hh : 0 ≤ h) (hi : 0 ≤ i) (ha : 2*i ≤ a) : 0 ≤ g a h i := by
  have hx : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hy : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  have hz : 0 ≤ (a:ℝ)-2*i := sub_nonneg.mpr (by exact_mod_cast ha)
  exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (offset_nonneg _ hi ha)

theorem g_mono (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : i ≤ j) (ha : 2*j ≤ a) :
    g a h j ≤ g a h i := by
  have hx : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hy : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  have hz : (i:ℝ) ≤ j := by exact_mod_cast hj
  have hy' := hx.trans hz
  have hu : 2*(j:ℝ) ≤ a := by exact_mod_cast ha
  have hv : 0 ≤ (a:ℝ) := by linarith
  unfold g
  apply mul_le_mul _ _ (offset_nonneg _ (by omega) ha) (div_nonneg (by linarith) (by positivity))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ (a:ℝ)+2*h+3 by positivity) (sub_nonneg.mpr hz)]
  unfold offsetAt
  split
  · exact le_rfl
  exact change_mono hi hj ha

end Patterns.Weighted.DimerSign
