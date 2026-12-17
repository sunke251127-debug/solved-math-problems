import Patterns.WeightedFamily

/-! Strict separation between the first candidate pair and all later
columns. Degenerate zero-weight rows on the degree scale are excluded. -/

noncomputable section
namespace Patterns.Weighted
namespace Separation

private def factor (m : Model) (c : ℝ) (k : ℕ) :=
  scale c k * ((k:ℝ)+m.degreeShift) / mass m (k+m.rowShift)^2

private theorem decomp (m : Model) (c : ℝ) (k : ℕ) :
    column m c k = scale c k + factor m c k * det m k := by
  unfold factor column gamma
  ring

private theorem monotone_scale {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    scale c k ≤ scale c (k+1) := by
  unfold scale
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem strict_scale {c : ℝ} (hc : 0 < c) (k : ℕ) :
    scale c k < scale c (k+1) := by
  unfold scale
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem factor_pos (m : Model) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : 1 ≤ k) :
    0 < factor m c k := by
  have hr : 0 < k := hk
  have hm := mass_pos m (k+m.rowShift)
  unfold factor scale
  positivity

private theorem strict_factor (m : Model) {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1)
    (hz : 0 < m.z) (k : ℕ) (hk : 1 ≤ k) :
    factor m c (k+2)*m.z^2 < factor m c k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 3 * scale c (k+2) < 4 * scale c k := by
    unfold scale
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hk',hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hc,sq_nonneg (k:ℝ)]
  let a := (k:ℝ)+m.degreeShift
  have ha : 1 ≤ a := le_add_of_le_of_nonneg hk' (Nat.cast_nonneg _)
  have hfac : scale c (k+2)*(a+2) < 4*(scale c k*a) := by
    have ht : 0 ≤ scale c (k+2) := by unfold scale; positivity
    nlinarith only [mul_lt_mul_of_pos_right hr (by linarith : 0 < a),
      mul_le_mul_of_nonneg_left (by linarith : a+2 ≤ 3*a) ht]
  have hl := mass_pos m (k+m.rowShift)
  have hd := mass_pos m (k+2+m.rowShift)
  have hm : 2*m.z*mass m (k+m.rowShift) ≤ mass m (k+2+m.rowShift) := by
    rw [show k+2+m.rowShift=k+m.rowShift+2 by omega]
    exact mass_two m _
  have hs := pow_le_pow_left₀ (by positivity) hm 2
  have hp : 0 < scale c k*a := by
    have : 0 < a := by linarith
    unfold scale
    positivity
  unfold factor
  rw [div_mul_eq_mul_div,show ((k+2:ℕ):ℝ)+m.degreeShift=a+2 by dsimp [a]; push_cast; ring,
    div_lt_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hl)]
  change scale c (k+2)*(a+2)*m.z^2*mass m (k+m.rowShift)^2 <
    scale c k*a*mass m (k+2+m.rowShift)^2
  nlinarith only [mul_lt_mul_of_pos_right hfac
    (by positivity : 0 < m.z^2*mass m (k+m.rowShift)^2),mul_le_mul_of_nonneg_left hs hp.le]

private theorem next_det (m : Model) (k : ℕ) (hk : 1 ≤ k) :
    det m (k+1) = -m.z*det m k := by
  unfold det
  rw [show k+1+m.rowShift-1=k+m.rowShift-1+1 by omega,pow_succ]
  ring

theorem step (m : Model) {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (hx : 0 < c ∨ (0 < m.z ∧ det m k ≠ 0)) :
    cutoff m c k < column m c (k+2) := by
  have h₁ := next_det m k hk
  have h₂ : det m (k+2)=m.z^2*det m k := by
    rw [next_det m (k+1) (by omega),h₁]
    ring
  rw [cutoff]
  by_cases hv : 0 < m.z ∧ det m k ≠ 0
  · rcases lt_or_gt_of_ne hv.2 with h|h
    · apply lt_of_le_of_lt (min_le_left _ _)
      rw [decomp,decomp,h₂,← mul_assoc (factor m c (k+2))]
      exact add_lt_add_of_le_of_lt
        ((monotone_scale hc k).trans (monotone_scale hc (k+1)))
        (mul_lt_mul_of_neg_right (strict_factor m hc hu hv.1 k hk) h)
    · apply lt_of_le_of_lt (min_le_right _ _)
      rw [decomp,decomp,h₁,h₂]
      have hl := mul_neg_of_pos_of_neg (factor_pos m hc (k+1) (by omega))
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hv.1) h)
      have hr := mul_pos (factor_pos m hc (k+2) (by omega)) (mul_pos (sq_pos_of_pos hv.1) h)
      exact add_lt_add_of_le_of_lt (monotone_scale hc (k+1)) (hl.trans hr)
  · have hcz := hx.resolve_right hv
    have h₀ : m.z=0 ∨ det m k=0 := by
      rcases m.hz.eq_or_lt with h|h
      · exact Or.inl h.symm
      · exact Or.inr (by by_contra he; exact hv ⟨h,he⟩)
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [decomp,decomp,h₁,h₂]
    rcases h₀ with h|h <;> simpa [h] using strict_scale hcz (k+1)

end Separation
end Patterns.Weighted
