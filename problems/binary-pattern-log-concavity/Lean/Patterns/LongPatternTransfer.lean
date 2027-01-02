import Patterns.LongPatternSlack

/-!
# Transfer the cross inequality without cancelling neighbors

Both neighbors are allowed to vanish. The proof multiplies only by
positive scale factors and never divides by either adjacent count.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

theorem transfer {n u s d α x y z X Y Z : ℝ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hun : u ≤ n) (hs : 0 < s)
    (hd : 0 ≤ d) (ha : 0 ≤ α) (h : α ≤ 1-4*d)
    (hx : Ratio n d x X) (hy : Ratio n d y Y) (hz : Ratio n d z Z)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hc : (s+1)*u*X*Z ≤ s*(u-1)*Y^2) :
    (s+1)*x*z ≤ s*(1-α/n)*y^2 := by
  have hn' : 0 < n := by linarith only [hn]
  have hu' : 0 < u := by linarith only [hu]
  have hd' : 0 < n-d := by linarith only [ha,h,hn]
  have hα : 0 ≤ 1-α/n := sub_nonneg.mpr ((div_le_one hn').mpr (by linarith only [h,hd,hn]))
  have hxz := mul_le_mul hx.upper hz.upper
    (mul_nonneg hn'.le (hz.nonnegative hn' (by linarith only [hd']) hZ)) (by positivity)
  have hyy := pow_le_pow_left₀ (mul_nonneg hd'.le hY) hy.lower 2
  rw [← mul_le_mul_iff_right₀ (show 0 < u*(n-d)^2*n^2 by positivity)]
  calc
    _ ≤ (u*(n-d)^2*(s+1)) * ((n+d)*X*((n+d)*Z)) := by
      linarith only [mul_le_mul_of_nonneg_left hxz
        (show 0 ≤ u*(n-d)^2*(s+1) by positivity)]
    _ ≤ s*((u-1)*(n+d)^2)*((n-d)*Y)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (n+d)^2*(n-d)^2 by positivity)]
    _ ≤ s*((1-α/n)*(u*(n-d)^2))*((n-d)*Y)^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (slack hn hun hd ha h) hs.le) (sq_nonneg _)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hyy
        (show 0 ≤ s*((1-α/n)*(u*(n-d)^2)) by positivity)]

end Patterns.Weighted.LongPattern
