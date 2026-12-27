import Patterns.DimerSignExchange

/-!
# Endpoint pairs in the comparison of tiling lengths

Beyond the central support both subtracted terms are zero,
except at offset one and left index minus one. At that index
the other factor has lower index zero or one and can be
compared by the elementary binomial recurrence.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a h x y : ℤ}

theorem exchange_nonneg
    (hh : W a x = 0 ∨ bin (a-y) (y+h) = 0) : 0 ≤ exchange a h x y := by
  have hz : W a x * bin (a-y) (y+h) = 0 := mul_eq_zero.mpr hh
  rw [exchange,hz,sub_zero]
  exact mul_nonneg (bin_nonneg _ _) (bin_nonneg _ _)

theorem beyond_right (hh : 0 ≤ h) (hy : a < 2*y) :
    0 ≤ paired a h x y := by
  apply add_nonneg
  · exact exchange_nonneg (.inr (bin_out (by omega)))
  exact exchange_nonneg (.inl (W_out (by omega)))

theorem beyond_left (hh : 0 ≤ h) (hx : x < -h) :
    0 ≤ paired a h x y := by
  apply add_nonneg
  · exact exchange_nonneg (.inl (W_out (by omega)))
  exact exchange_nonneg (.inr (bin_out (by omega)))

theorem bin_one (hn : 0 ≤ a) : bin a 1 = (a:ℝ) := by
  have he := horizontal a 0
  have h₀ : bin a 0 = 1 := by simp [bin,hn]
  simpa [h₀] using he

theorem boundary_pair (hy : 1 ≤ y) (ha : 2*y ≤ a) :
    0 ≤ paired a 1 (-1) y := by
  apply add_nonneg
  · exact exchange_nonneg (.inl (W_out (.inl (by decide))))
  have hy' : 1 ≤ (y:ℝ) := by exact_mod_cast hy
  have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  have hz : bin (a+1) 0 = 1 := by simp [bin,show 0 ≤ a+1 by omega]
  rw [exchange,show a-(-1)=a+1 by ring,show (-1:ℤ)+1=0 by decide,zero_add,
    bin_one (by omega),hz,Int.cast_add,Int.cast_one,unit_prev ha,← unit_mul ha]
  calc
    _ ≤ unit a y * (((a:ℝ)+1)*(y-1)+2*y) :=
      mul_nonneg (unit_nonneg ha) (add_nonneg
        (mul_nonneg (by linarith) (by linarith)) (by linarith))
    _ = _ := by ring

end Patterns.Weighted.DimerSign
