import Patterns.AxisFlowSaddleBlock

/-!
# An algebraic bound for the missing monomer mass

Reserve three equal blocks, each of size floor p/6.
This handles both denominators and the extra
length factor uniformly in the actual width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem missing_share (hp : 55 ≤ p) (hj : j = p/6) (hx : 0 < x)
    (hu : x < 1) (hz : 0 < z) :
    (1-Density.share p x z)*p*(1-x)*((p:ℝ)^2*x^(3*j)) ≤ 1372*z*x^p := by
  have hh := monomer_penalty (by omega : 0 < p) hx hu hz
  have he := (sub_pos.mpr (Density.share_bounds (by omega : 0 < p) hx hu hz).2).le
  obtain ⟨ha,hb⟩ := sixth_step hp hj hx hu hz
  have hc : (1-Density.share p x z)*(p*x^j)^2 ≤ 196*z*x^p := by
    linarith only [hh,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ha 2) he]
  have ht := mul_le_mul hc hb
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hu).le) (pow_pos hx j).le)
    (by positivity)
  rw [Nat.mul_comm 3 j,pow_mul]
  linarith only [ht]

theorem saddle_penalty (hp : 55 ≤ p) (hj : j = p/6) (hx : 0 < x)
    (hu : x < 1) (hz : 0 < z) (hl : z/(p:ℝ)^2 ≤ 85*w^2) :
    (1-Density.share p x z)*p*(1-x) ≤ 116620*w^2*x^(p-3*j) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega : 0 < p)
  rw [div_le_iff₀ (by positivity)] at hl
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ)^2*x^(3*j) by positivity)
  apply (missing_share hp hj hx hu hz).trans
  have he : x^p = x^(p-3*j)*x^(3*j) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : 3*j ≤ p)]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ x^(p-3*j)*x^(3*j) by positivity)]

end Patterns.Weighted.AxisFlow
