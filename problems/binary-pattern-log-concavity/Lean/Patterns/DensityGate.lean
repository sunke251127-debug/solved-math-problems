import Patterns.DensityKernel

/-! The cubic that separates short and long extra patterns. -/

noncomputable section
namespace Patterns.Density

theorem cubic_pos {e : ℝ} (he : 0 ≤ e) :
    e*(1-e^2) < (15/11-e)^2 := by
  have h₁ := mul_nonneg (sq_nonneg (e-4/5)) (show 0 ≤ e + 8/5 by linarith)
  linarith [sq_nonneg (e - 4/5 - 57/550)]

theorem cubic_witness :
    (4/3-(5:ℝ)/6)^2 - (5:ℝ)/6*(1-((5:ℝ)/6)^2) = -1/216 := by norm_num

private lemma core_gate {c e m : ℝ} (hc : -(1/2) ≤ c) (hc' : c ≤ 11/2)
    (hm : 0 ≤ m) (hm' : m - c ≤ 1/2) (he : 0 < e) (he' : e < 1) :
    e*(1-e^2)*(c-m)^2 ≤ (2+(1-e)*c)^2 := by
  have hs : 0 < 1-e^2 := by nlinarith
  by_cases hcm : m ≤ c
  · have h₀ : 0 ≤ c := hm.trans hcm
    have h₁ : (c - m)^2 ≤ c^2 := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr hcm) (sub_le_self _ hm) 2
    calc
      _ ≤ e*(1-e^2)*c^2 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ (15/11-e)^2*c^2 :=
        mul_le_mul_of_nonneg_right (cubic_pos he.le).le (sq_nonneg c)
      _ ≤ _ := by
        rw [← mul_pow]
        apply pow_le_pow_left₀
        · exact mul_nonneg (by linarith) h₀
        · linarith
  · have h₀ : (c-m)^2 ≤ 1/4 := by nlinarith
    have h₁ : e*(1-e^2) ≤ 1 := by nlinarith [mul_nonneg he.le (sq_nonneg e)]
    have h₂ : 3/2 ≤ 2+(1-e)*c := by
      linarith [mul_nonneg (sub_nonneg.mpr he'.le) (sub_nonneg.mpr hc)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (c-m))]

private lemma surplus {t m w B e : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hm' : m ≤ t)
    (hw : w ≤ m*(1+m)) (he : 0 < e) (hb : 3/2 ≤ B) :
    t*(1+t) + e*w + B^2 < (B+t+e*m)^2 := by
  have h₀ := mul_nonneg (mul_nonneg he.le hm) (show 0 ≤ 2*t-m by linarith)
  have h₁ := mul_nonneg (show 0 ≤ 2*B-3 by linarith) (show 0 ≤ t+e*m by positivity)
  linarith [mul_le_mul_of_nonneg_left hw he.le, sq_nonneg (e*m), mul_nonneg he.le hm]

theorem short_gate {p : ℕ} {x e : ℝ} (hp : 0 < p) (hp' : p ≤ 13)
    (hx : 0 < x) (h : x < 1) (he : 0 < e) (he' : e < 1) :
    spread p x e < slope p x e ^ 2 := by
  have hlo : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hhi : (p:ℝ) ≤ 13 := by exact_mod_cast hp'
  have hc : -(1/2) ≤ cost p := by unfold cost; linarith
  have ht := core_gate hc (show cost p ≤ 11/2 by unfold cost; linarith)
    (mean_nonneg hp hx h) (by unfold cost; linarith [mean_midpoint hp hx h]) he he'
  have hb : 3/2 ≤ 2 + (1-e)*cost p := by
    linarith [mul_nonneg (sub_nonneg.mpr he'.le) (sub_nonneg.mpr hc)]
  have hi := surplus (geom_pos hx h) (mean_nonneg hp hx h) (mean_le_geom hp hx h)
    (variance_le hp hx h) he hb
  unfold spread slope
  linarith

end Patterns.Density
