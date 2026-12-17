import Patterns.PathCore
import Patterns.PathCassini

/-! Log-concavity after dividing the reversed coefficients by a binomial.
The two new factors are the ratio of a linear function and a constant. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

private def ratio (h p D j : ℕ) : ℝ :=
  (((h:ℝ)+p+j) / (2*(2*(j:ℝ)+2*p+1))) *
    (((h:ℝ)-j)/((D:ℝ)-j)) * (w.linear h p (j+1)/w.linear h p j) / w.z

private theorem normalized_next {h p D j : ℕ} (hp : p ≤ 1) (hx : 1 ≤ h+p)
    (hD : h ≤ D) (hz : 0 < w.z) (hj : j < h) :
    w.normalized h p D (j+1) = w.normalized h p D j * w.ratio h p D j := by
  have h1 := w.normalized_factor D hx hj.le
  have h2 := w.normalized_factor D hx (show j+1 ≤ h by omega)
  rw [core_next hp hD, rate, if_pos hj] at h2
  rw [show h-j=h-(j+1)+1 by omega, pow_succ] at h1
  have hl := w.linear_pos hx hj.le hz
  have hd : (0:ℝ) < D-(j:ℝ) := sub_pos.mpr (by exact_mod_cast (show j < D by omega))
  have ha : 0 < (h:ℝ)+p+j+1 := by positivity
  have hb : 0 < 2*(2*(j:ℝ)+2*p+1) := by positivity
  push_cast at h2
  rw [← add_assoc ((h:ℝ)+p) j 1] at h2
  unfold ratio
  have hu : ((h:ℝ)+p+j)*w.normalized h p D j =
      w.linear h p j * w.z^(h-(j+1)) * core h p D j := by
    apply mul_right_cancel₀ hz.ne'
    linear_combination h1
  apply mul_left_cancel₀ (mul_ne_zero ha.ne' hz.ne')
  rw [h2]
  field_simp
  linear_combination -((h:ℝ)-j)*w.linear h p (j+1) * hu

private theorem ratio_anti {h p D i j : ℕ} (hx : 1 ≤ h+p)
    (hD : h ≤ D) (hz : 0 < w.z) (hij : i ≤ j) (hj : j < h) :
    w.ratio h p D j ≤ w.ratio h p D i := by
  have hi : i < h := by omega
  have hD' : (h:ℝ) ≤ D := by exact_mod_cast hD
  have hj' : (j:ℝ) < h := by exact_mod_cast hj
  have hi' : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hp : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hli := w.linear_pos hx hi.le hz
  have hlj := w.linear_pos hx hj.le hz
  have hlj' := w.linear_pos hx (show j+1 ≤ h by omega) hz
  have hf : w.linear h p (j+1)/w.linear h p j ≤ w.linear h p (i+1)/w.linear h p i := by
    apply (div_le_div_iff₀ hlj hli).mpr
    unfold linear
    push_cast
    linear_combination mul_nonneg (sub_nonneg.mpr hi') (sq_nonneg (2*w.z-w.c))
  unfold ratio
  apply div_le_div_of_nonneg_right _ hz.le
  refine mul_le_mul ?_ hf (div_nonneg hlj'.le hlj.le) ?_
  · apply mul_le_mul
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg (show 0 ≤ 2*(h:ℝ)-1 by linarith) (sub_nonneg.mpr hi')]
    · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD') (sub_nonneg.mpr hi')]
    · apply div_nonneg <;> linarith
    · positivity
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))

theorem normalized_ordered {h p D : ℕ} (hp : p ≤ 1) (hx : 1 ≤ h+p)
    (hD : h ≤ D) : Ordered (w.normalized h p D) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with heq | hlt
  · subst j; rw [mul_comm]
  have nn := mul_nonneg (w.normalized_nn h p D (i+1)) (w.normalized_nn h p D j)
  by_cases hj : j < h
  · rcases w.hz.eq_or_lt with hz | hz
    · have ht : w.normalized h p D i = 0 := by
        rw [normalized, w.zero_support _ _ hz.symm (by omega), zero_div]
      rw [ht, zero_mul]
      exact nn
    rw [w.normalized_next hp hx hD hz hj, w.normalized_next hp hx hD hz (hlt.trans hj)]
    nlinarith only [mul_le_mul_of_nonneg_left (w.ratio_anti hx hD hz hij hj)
      (mul_nonneg (w.normalized_nn h p D i) (w.normalized_nn h p D j))]
  · have ht : w.normalized h p D (j+1) = 0 := by
      rw [normalized, w.tile_zero _ _ (by omega), zero_div]
    rw [ht, mul_zero]
    exact nn

end Law
end Patterns.EdgePath
