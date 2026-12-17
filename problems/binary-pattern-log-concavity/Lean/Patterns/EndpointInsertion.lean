import Patterns.EndpointBudget
import Patterns.EndpointDegree
import Patterns.EndpointMarker

/-! Dominate the actual two-term recurrence by the shifted insertion.
No division by a possibly vanishing domino contribution is needed. -/

noncomputable section
namespace Patterns.Weighted.Endpoint
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {A B X Y : Coeffs} {z l : ℝ} {n p : ℕ}

private def early (X : Coeffs) : Coeffs := fun i => X (i+1)

private theorem early_product (h : A 0 = 0) (X : Coeffs) :
    early A ⊛ X = early (A ⊛ X) := by
  funext t
  simp only [early, convolve]
  rw [sum_range_succ' _ (t+1)]
  simp only [h,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub]

private theorem blend_product (p : ℕ) (l : ℝ) (X : Coeffs) :
    blend p l ⊛ X = (step p ⊛ X) + l • early (step p ⊛ X) := by
  change (step p+l • early (step p)) ⊛ X = _
  rw [Length.add_left,scale_product,early_product (step_kernel p).zero]

private theorem exchange {a b d r s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : 0 ≤ z) (hl : 0 ≤ l) (h1 : b*r ≤ s*a) (h2 : b*t ≤ s*d)
    (h3 : z*d ≤ l*b) :
    (r+z*t)*(a+l*b) ≤ (r+l*s)*(a+z*d) := by
  apply le_of_mul_le_mul_left _ hb
  have h4 := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1)
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ z*(a+l*b) by positivity)
  linarith only [h4,h5]

private theorem domination (hX : Kernel X) (hp : X n ≤ X (n+1))
    (hn : 0 < X n) (hY : 0 ≤ Y n)
    (ho : Precedes X (delay Y 1)) (hz : 0 ≤ z) (hl : 0 ≤ l)
    (h3 : z*Y n ≤ l*X (n+1)) (s : ℕ) :
    available s (X+z • Y) n ≤ available s (X+l • early X) n := by
  have he : Precedes (early X) X := by
    intro i j hij
    rw [early,early,mul_comm]
    exact hX.cross i j 1 hij
  have hf : Precedes (early X) Y := by
    intro i j hij
    have hm := ho (i+1) (j+1) (by omega)
    simpa only [delay,Nat.add_sub_cancel] using hm
  have h1 := prefix_average he n
  have h2 := prefix_average hf n
  have ht : 0 < early X n := hn.trans_le hp
  have ha : 0 < X n+z*Y n := by positivity
  have hb : 0 < X n+l*early X n := by positivity
  rw [available,available,Length.add_right,Length.add_right,right_scale,right_scale]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [div_le_div_iff₀ ha hb,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (exchange hn ht hz hl h1 h2 h3) (by positivity)

variable {Z : ℝ} (m : Model Z) (p c : ℕ)

theorem domino_mass (i n : ℕ) (hl : 0 ≤ l) (hz : m.z ≤ l*(p:ℝ)^2) :
    m.z*(domino p ⊛ tiles m p c i) n ≤ l*(step p ⊛ tiles m p c (i+1)) (n+1) := by
  have h1 : ∀ t, (((p:ℝ)^2) • domino p) t ≤ early (step p ⊛ step p) t :=
    shifted_square p
  have h2 := left_mono h1 (tiles_nn m p c i) n
  rw [scale_product,early_product ((step_kernel p).product (step_kernel p)).zero,
      Length.assoc,Pi.smul_apply,smul_eq_mul,early] at h2
  have h3 := right_mono (with_step m p c i) (step_kernel p).nn (n+1)
  calc
    _ ≤ (l*(p:ℝ)^2)*(domino p ⊛ tiles m p c i) n :=
      mul_le_mul_of_nonneg_right hz (convolve_nn (domino_nn p) (tiles_nn m p c i) n)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h2.trans h3) hl

theorem blend_dominates (i n : ℕ) (hb : m.boundary ≤ 1) (hl : 0 ≤ l)
    (hz : m.z ≤ l*(p:ℝ)^2) (ho : ∀ t ≤ i, Ordered m p c t)
    (hX : Kernel (tiles m p c (i+1))) (hn : 0 < (step p ⊛ tiles m p c (i+1)) n) :
    available (c+(i+2)) (tiles m p c (i+2)) n ≤
      available (c+(i+2)) (blend p l ⊛ tiles m p c (i+1)) n := by
  rw [tiles,blend_product]
  exact domination ((step_kernel p).product hX)
    (((tiles_free m p c (i+1)).insert p).monotone (by omega) (Nat.le_succ n))
    hn (convolve_nn (domino_nn p) (tiles_nn m p c i) n)
    (domino_order m p c hb i (fun t ht => ho t ht.le) (ho i le_rfl))
    m.hz hl (domino_mass m p c i n hl hz) _

/-- Quantitative insertion for the actual tiling rows, given the local
order and marked inequalities. The same statement works at either boundary. -/
theorem insertion_gap (i n : ℕ) (hb : m.boundary ≤ 1) (hl : 0 ≤ l)
    (hz : m.z ≤ l*(p:ℝ)^2) (ho : ∀ t ≤ i, Ordered m p c t)
    (hX : Kernel (tiles m p c (i+1)))
    (hs : Precedes (moment (tiles m p c (i+1)))
      ((1/4:ℝ) • tiles m p c (i+1)+unitPart ⊛ tiles m p c (i+1)))
    (hm : Budget (blend p l) (companion (blend p l)) (11/50) (c+(i+1)) (tiles m p c (i+1)))
    (ha : 0 < tiles m p c (i+1) n) (hn : 0 < (step p ⊛ tiles m p c (i+1)) n) :
    3/(100*((p:ℝ)+1)) ≤ available (c+(i+1)) (tiles m p c (i+1)) n -
      available (c+(i+2)) (tiles m p c (i+2)) n := by
  have h1 : 0 < (blend p l ⊛ tiles m p c (i+1)) n := by
    rw [blend_product,Pi.add_apply,Pi.smul_apply,smul_eq_mul,early]
    exact add_pos_of_pos_of_nonneg hn (mul_nonneg hl (convolve_nn (step_kernel p).nn hX.nn _))
  have h2 (t : ℕ) : blend p l t ≤ moment (blend p l) t :=
    (le_add_of_nonneg_right (convolve_nn unit_kernel.nn (blend_nn p hl) t)).trans
      (first_moment (blend_mono p hl) (blend_zero p l) t)
  have h3 := hm.insert hX (blend_nn p hl) (by omega) (by norm_num) (by norm_num)
    (by positivity : (0:ℝ) < p+1) hs (companion_order p hl) (companion_prefix _)
    ha h1 (h1.trans_le (left_mono h2 hX.nn n))
    (marker_upper m p c (i+1) n (blend_mono p hl) (blend_zero p l))
  have h4 := blend_dominates m p c i n hb hl hz ho hX hn
  rw [show 3/(100*((p:ℝ)+1)) = (1/4-11/50)/((p:ℝ)+1) by field_simp; ring]
  exact h3.trans (sub_le_sub_left h4 _)

end Patterns.Weighted.Endpoint
