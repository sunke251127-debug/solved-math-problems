import Patterns.ThresholdPolynomial

/-! One crossing in length, and one crossing in weight for each length. -/

noncomputable section
namespace Patterns.Weighted.Threshold

variable {x y z t : ℝ}

private theorem inv_window (hz : 22/5 ≤ z) (hu : z ≤ 9/2) :
    2/9 ≤ z⁻¹ ∧ z⁻¹ ≤ 1 := by
  have hp : 0 < z := by linarith
  rw [← one_div, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

private theorem lower_pos {u : ℝ} (hx : 0 ≤ x) (hu : 2/9 ≤ u) (hv : u ≤ 1) :
    0 < lower x u := by
  obtain ⟨a,b,c,d,e,f⟩ := coefficients_pos hu hv
  unfold lower
  positivity

private theorem lower_strict {u v : ℝ} (hx : 0 ≤ x)
    (hu : 0 ≤ u) (h : u < v) (hv : v ≤ 1) : lower x u < lower x v := by
  obtain ⟨_,a,b,c,d,e⟩ := coefficients_mono hu h.le hv
  have H : c0 u < c0 v := by unfold c0; linarith
  unfold lower
  exact add_lt_add_of_le_of_lt
    (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right a (by positivity))
      (mul_le_mul_of_nonneg_right b (by positivity)))
      (mul_le_mul_of_nonneg_right c (by positivity)))
      (mul_le_mul_of_nonneg_right d (by positivity)))
      (mul_le_mul_of_nonneg_right e hx)) H

theorem step_weight (hx : 0 ≤ x) (hz : 22/5 ≤ z) (h : z < t) (ht : t ≤ 9/2)
    (hs : 0 ≤ step x z) : 0 < step x t := by
  have zp : 0 < z := by linarith
  have tp := zp.trans h
  have hi := inv_lt_inv₀ tp zp |>.2 h
  have hv := (inv_window hz (h.le.trans ht)).2
  have hn := inv_nonneg.mpr tp.le
  have a := (coefficients_mono hn hi.le hv).1
  have b := lower_strict hx hn hi hv
  rw [step_eq x zp] at hs
  rw [step_eq x tp]
  apply mul_pos (by positivity)
  have d := nonneg_of_mul_nonneg_right hs (by positivity : 0 < z^5)
  exact sub_pos.mpr (b.trans_le ((sub_nonneg.mp d).trans
    (mul_le_mul_of_nonneg_right a (by positivity))))

private theorem cross (hx : 0 ≤ x) (h : x < y) (i : ℕ) (hi : i ≤ 6) :
    x^6*y^i ≤ y^6*x^i := by
  have hy := hx.trans h.le
  calc
    x^6*y^i = x^(6-i)*(x^i*y^i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    _ ≤ y^(6-i)*(x^i*y^i) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h.le _) (by positivity)
    _ = y^6*x^i := by
      rw [mul_comm (x^i), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

private theorem lower_cross {u : ℝ} (hx : 0 ≤ x) (h : x < y)
    (hu : 2/9 ≤ u) (hv : u ≤ 1) :
    x^6 * lower y u < y^6 * lower x u := by
  obtain ⟨a,b,c,d,e,f⟩ := coefficients_pos hu hv
  have g : ∀ i : ℕ, i ≤ 6 → ∀ w : ℝ, 0 < w → x^6*(w*y^i) ≤ y^6*(w*x^i) := by
    intro i hi w hw
    rw [mul_left_comm, mul_left_comm (y^6)]
    exact mul_le_mul_of_nonneg_left (cross hx h i hi) hw.le
  have r := g 1 (by decide) _ e
  simp only [pow_one] at r
  unfold lower
  simp only [mul_add]
  exact add_lt_add_of_le_of_lt (add_le_add (add_le_add (add_le_add (add_le_add
    (g 5 (by decide) _ a) (g 4 (by decide) _ b)) (g 3 (by decide) _ c))
    (g 2 (by decide) _ d)) r)
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hx (by decide)) f)

theorem step_length (hx : 0 ≤ x) (h : x < y) (hz : 22/5 ≤ z) (hu : z ≤ 9/2)
    (hs : 0 ≤ step x z) : 0 < step y z := by
  have zp : 0 < z := by linarith
  obtain ⟨a,b⟩ := inv_window hz hu
  have c := lower_cross hx h a b
  have hy := hx.trans_lt h
  rw [step_eq x zp] at hs
  rw [step_eq y zp]
  have d := nonneg_of_mul_nonneg_right hs (by positivity : 0 < z^5)
  have e := mul_le_mul_of_nonneg_left (sub_nonneg.mp d) (by positivity : 0 ≤ y^6)
  have l : x^6 * lower y z⁻¹ < x^6 * (lead z⁻¹*y^6) := by
    apply c.trans_le
    exact e.trans_eq (by ring)
  exact mul_pos (by positivity) (sub_pos.mpr (lt_of_mul_lt_mul_left l (by positivity)))

theorem quartic_nonpos (hx : 0 ≤ x) (hz : 22/5 ≤ z) (hu : z ≤ 9/2)
    (h : quartic z ≤ 0) : step x z < 0 := by
  have zp : 0 < z := by linarith
  obtain ⟨a,b⟩ := inv_window hz hu
  have hc := lower_pos hx a b
  have hl : z^5 * lead z⁻¹ ≤ 0 := by
    rw [lead_eq zp]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  rw [step_eq x zp]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg
      (nonpos_of_mul_nonpos_right hl (by positivity : 0 < z^5)) (by positivity)).trans_lt hc))

end Patterns.Weighted.Threshold
