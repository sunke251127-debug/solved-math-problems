import Patterns.SlopeLoss
import Patterns.RayRates
import Patterns.JointBound

/-!
# An optimal global bound on the fall of the reference

The odd term lies between two parallel lines. Adding the absolute
limiting slope times the weight makes both reference branches
nondecreasing, including at a change of branch.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Ray Low

variable {P K j : ℕ} {z w : ℝ}

def width (P j : ℕ) : ℝ :=
  (P:ℝ)^2 * (((j/2:ℕ):ℝ)*(((j/2:ℕ):ℝ)+2)/3)

theorem width_eq (ho : j%2 = 1) (P : ℕ) :
    width P j = (P:ℝ)^2 * (((j:ℝ)-1)*(j+3)/12) := by
  have he : (j:ℝ) = 2*↑(j/2:ℕ)+1 := by exact_mod_cast (by omega : j = 2*(j/2)+1)
  rw [width,he]
  ring

theorem correct (ho : j%2 = 1) (t : ℝ) :
    oddGap j t + 4/((j:ℝ)+2)*t =
      scale 1 j + 4/((j:ℝ)+2)*error (j/2) t := by
  have he : (j:ℝ) = 2*↑(j/2:ℕ)+1 := by exact_mod_cast (by omega : j = 2*(j/2)+1)
  rw [error,show 2*(j/2)+1 = j by omega,oddGap,scale,show (j:ℝ)+1+1 = j+2 by ring,he]
  field_simp
  ring

theorem correct_at (ho : j%2 = 1) (P : ℕ) (z : ℝ) :
    oddGap j (z/(P:ℝ)^2) + rate P j*z =
      scale 1 j + 4/((j:ℝ)+2)*error (j/2) (z/(P:ℝ)^2) := by
  rw [← correct ho,rate]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem odd_corrected (ho : j%2 = 1) (P : ℕ) (hz : 0 ≤ z) (h : z ≤ w) :
    oddGap j (z/(P:ℝ)^2) + rate P j*z ≤ oddGap j (w/(P:ℝ)^2) + rate P j*w := by
  rw [correct_at ho,correct_at ho]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (error_mono (by positivity) (div_le_div_of_nonneg_right h (by positivity)) _) (by positivity))

theorem corrected (hp : 1 ≤ P) (K : ℕ) (hz : 0 ≤ z) (h : z ≤ w) :
    reference P K z + rate P (firstOddAtLeast K)*z ≤
      reference P K w + rate P (firstOddAtLeast K)*w := by
  let j := firstOddAtLeast K
  have hh : reference P K w = scale 1 K ∨ reference P K w = oddGap j (w/(P:ℝ)^2) :=
    min_choice _ _
  rcases hh with he|he
  · rw [he]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left h (rate_pos hp _).le)
  rw [he]
  exact (add_le_add (min_le_right _ _) le_rfl).trans
    (odd_corrected (firstOddAtLeast_odd K) P hz h)

theorem lower (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    scale 1 K - rate P (firstOddAtLeast K)*z ≤ reference P K z := by
  have hh := corrected hp K le_rfl hz
  rw [Joint.reference_zero _ hk,mul_zero,add_zero] at hh
  exact sub_le_iff_le_add.mpr hh

theorem upper (hp : 1 ≤ P) (K : ℕ) (hz : 0 ≤ z) :
    let j := firstOddAtLeast K
    reference P K z ≤ scale 1 j - rate P j * (z - width P j) := by
  let j := firstOddAtLeast K
  have he : 0 < (P:ℝ) := by exact_mod_cast hp
  have hh := mul_le_mul_of_nonneg_left
    (error_le (show 0 ≤ z/(P:ℝ)^2 by positivity) (j/2))
    (by positivity : 0 ≤ 4/((j:ℝ)+2))
  have hw : rate P j*width P j =
      4/((j:ℝ)+2)*(((j/2:ℕ):ℝ)*(((j/2:ℕ):ℝ)+2)/3) := by
    rw [rate,width]
    field_simp
  rw [← hw] at hh
  have ho : j%2 = 1 := firstOddAtLeast_odd _
  have hl := correct_at ho P z
  apply (min_le_right _ _).trans
  linarith only [hl,hh]

end Patterns.Weighted.Slope
