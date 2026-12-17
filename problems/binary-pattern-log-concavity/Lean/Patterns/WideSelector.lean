import Patterns.WideCutoff

/-! The two possible columns on the negative parity and an exact polynomial sign test. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

/-- Choose the first retained nonpositive determinant. -/
def front (K : ℕ) := if det m K ≤ 0 then K else K+1

def switchValue (k : ℕ) : ℝ :=
  ((k:ℝ)+m.degreeShift)*mass m (k+m.rowShift+2)^2 -
    ((k:ℝ)+m.degreeShift+2)*(m.z*mass m (k+m.rowShift))^2

theorem front_bounds (K : ℕ) (hk : 1 ≤ K) :
    K ≤ front m K ∧ front m K ≤ K+1 ∧ det m (front m K) ≤ 0 := by
  unfold front
  split
  · next h => exact ⟨le_rfl,by omega,h⟩
  · next h =>
    rw [det_succ m K hk]
    exact ⟨by omega,le_rfl,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz)
      (le_of_not_ge h)⟩

theorem gamma_order (k : ℕ) (h : det m k ≤ 0) : gamma m k ≤ 1 := by
  unfold gamma
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (sq_nonneg _))

theorem gamma_order' (k : ℕ) (h : 0 ≤ det m k) : 1 ≤ gamma m k := by
  unfold gamma
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by positivity) h) (sq_nonneg _))

theorem gamma_diff (k : ℕ) (hk : 1 ≤ k) :
    (gamma m (k+2)-gamma m k) * (mass m (k+m.rowShift)^2 * mass m (k+m.rowShift+2)^2)
      = -det m k * switchValue m k := by
  have h₁ := mass_pos m (k+m.rowShift)
  have h₂ := mass_pos m (k+m.rowShift+2)
  rw [gamma,gamma,det_next_pair m k hk, show k+2+m.rowShift=k+m.rowShift+2 by omega,
    switchValue]
  push_cast
  field_simp
  ring

theorem gamma_le_pair_iff (k : ℕ) (hk : 1 ≤ k) (hd : det m k < 0) :
    gamma m k ≤ gamma m (k+2) ↔ 0 ≤ switchValue m k := by
  have hpos := mul_pos (sq_pos_of_pos (mass_pos m (k+m.rowShift)))
    (sq_pos_of_pos (mass_pos m (k+m.rowShift+2)))
  rw [← sub_nonneg, ← mul_nonneg_iff_left_nonneg_of_pos hpos, gamma_diff m k hk,
    mul_nonneg_iff_right_nonneg_of_pos (neg_pos.mpr hd)]

theorem gamma_tie_pair_iff (k : ℕ) (hk : 1 ≤ k) (hd : det m k < 0) :
    gamma m k = gamma m (k+2) ↔ switchValue m k = 0 := by
  have hpos := mul_pos (sq_pos_of_pos (mass_pos m (k+m.rowShift)))
    (sq_pos_of_pos (mass_pos m (k+m.rowShift+2)))
  rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_right hpos.ne', gamma_diff m k hk,
    mul_eq_zero_iff_left (neg_ne_zero.mpr hd.ne)]

namespace Family

variable (w : Family Z)

theorem front_min (useDegree : Bool) (hc : w.correction useDegree = 0)
    (K : ℕ) (hk : 1 ≤ K) :
    w.fourBest useDegree K =
    min (gamma w.model (front w.model K)) (gamma w.model (front w.model K+2)) := by
  have hz (k : ℕ) : column w.model 0 k = gamma w.model k := by
    simp [column, scale, div_self (show (k:ℝ)+1 ≠ 0 by positivity)]
  simp only [fourBest, best, cutoff, hc, hz, front]
  have hd := det_succ w.model K hk
  have hd' := det_succ w.model (K+2) (by omega)
  have h₂ := det_next_pair w.model K hk
  have hn := neg_nonpos.mpr w.model.hz
  split
  · next h =>
    have h' : det w.model (K+1) ≥ 0 := by rw [hd]; exact mul_nonneg_of_nonpos_of_nonpos hn h
    have ht : det w.model (K+2) ≤ 0 := by rw [h₂]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    have hu : det w.model (K+2+1) ≥ 0 := by rw [hd']; exact mul_nonneg_of_nonpos_of_nonpos hn ht
    rw [min_eq_left ((gamma_order _ _ h).trans (gamma_order' _ _ h')),
        min_eq_left ((gamma_order _ _ ht).trans (gamma_order' _ _ hu))]
  · next h =>
    have h₀ := le_of_not_ge h
    have h' : det w.model (K+1) ≤ 0 := by rw [hd]; exact mul_nonpos_of_nonpos_of_nonneg hn h₀
    have ht : det w.model (K+2) ≥ 0 := by rw [h₂]; exact mul_nonneg (sq_nonneg _) h₀
    have hu : det w.model (K+2+1) ≤ 0 := by rw [hd']; exact mul_nonpos_of_nonpos_of_nonneg hn ht
    rw [min_eq_right ((gamma_order _ _ h').trans (gamma_order' _ _ h₀)),
        min_eq_right ((gamma_order _ _ hu).trans (gamma_order' _ _ ht))]

end Family

end Patterns.Weighted
