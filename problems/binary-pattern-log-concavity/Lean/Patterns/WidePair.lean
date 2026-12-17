import Patterns.WideGrowth
import Patterns.WeightedFamily

/-! Comparing consecutive pairs of fixed-column limits at arbitrary activities. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

private theorem scale_order {c : ℝ} (hc : 0 ≤ c) {k j : ℕ} (h : k ≤ j) :
    scale c k ≤ scale c j := by
  have h' : (k:ℝ) ≤ j := by exact_mod_cast h
  unfold scale
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right h' hc]

private theorem column_add (c : ℝ) (k : ℕ) :
    column m c k = scale c k + weightFactor m c k * det m k / mass m (k+m.rowShift)^2 := by
  unfold column gamma weightFactor
  ring

theorem det_succ (k : ℕ) (hk : 1 ≤ k) : det m (k+1) = -m.z * det m k := by
  unfold det
  rw [show k+1+m.rowShift-1 = k+m.rowShift-1+1 by omega, pow_succ]
  ring

theorem det_next_pair (k : ℕ) (hk : 1 ≤ k) : det m (k+2) = m.z^2 * det m k := by
  rw [det_succ m (k+1) (by omega), det_succ m k hk]
  ring

theorem next_if_negative {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : 1 ≤ k)
    (h : det m k ≤ 0) (hr : contracts m c k) :
    column m c k ≤ column m c (k+2) := by
  rw [column_add,column_add,det_next_pair m k hk,show k+2+m.rowShift=k+m.rowShift+2 by omega]
  apply add_le_add (scale_order hc (by omega))
  apply (div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _))).mpr
  unfold contracts at hr
  nlinarith only [mul_le_mul_of_nonpos_right hr h]

theorem next_if_positive {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (hk : 1 ≤ k)
    (h : 0 ≤ det m k) : column m c (k+1) ≤ column m c (k+2) := by
  rw [column_add,column_add,det_next_pair m k hk,det_succ m k hk]
  apply add_le_add (scale_order hc (by omega))
  refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    (div_nonneg ?_ (sq_nonneg _))
  · exact mul_nonpos_of_nonneg_of_nonpos (factor_nonneg m hc _)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) h)
  · exact mul_nonneg (factor_nonneg m hc _) (mul_nonneg (sq_nonneg _) h)

namespace Family

variable (w : Family Z)

/-- Any of the three conditions removes the short-boundary exceptions. -/
def pairRange (K : ℕ) : Prop := 3 ≤ K ∨ 3 ≤ w.a+w.b ∨ w.base=w.start

theorem wide_step (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) (hl : w.pairRange k) :
    w.best useDegree k ≤ column w.model (w.correction useDegree) (k+2) := by
  have hc : 0 ≤ w.correction useDegree := by unfold correction; split <;> positivity
  have hd : w.correction useDegree ≤ w.model.degreeShift := by
    unfold correction; split <;> simp
  have hs : w.model.rowShift ≤ 1 := by simp only [model]; split <;> decide
  have he : w.model.boundary ≤ 1 := by simp only [model]; split <;> norm_num
  have hb : w.model.boundary = 0 ∨ w.model.degreeShift = 0 := by
    cases hx : w.base <;> cases hy : w.start <;> simp [hx, hy, model]
  have h : 3 ≤ k ∨ 3 ≤ w.model.p ∨ w.model.boundary = 0 := by
    rcases hl with h|h|h
    · exact Or.inl h
    · exact Or.inr (.inl (by simp only [model]; exact_mod_cast h))
    · exact Or.inr (.inr (by simp [model,h]))
  unfold best cutoff
  rcases lt_or_ge (det w.model k) 0 with hn|hn
  · exact (min_le_left _ _).trans (next_if_negative _ hc k hk hn.le
      (contracts_on_negative _ hc hd hs he hb k hk h hn))
  · exact (min_le_right _ _).trans (next_if_positive _ hc k hk hn)

theorem wide_le (useDegree : Bool) (K k : ℕ) (hK : 1 ≤ K) (hk : K ≤ k)
    (hl : w.pairRange K) : w.best useDegree K ≤ column w.model (w.correction useDegree) k := by
  have hb : w.best useDegree K ≤ w.best useDegree k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hu : w.pairRange j := Or.imp_left (fun h => le_trans h hj) hl
      exact le_min (ih.trans (min_le_right _ _)) (ih.trans (w.wide_step useDegree j (by omega) hu))
  exact hb.trans (min_le_left _ _)

end Family

end Patterns.Weighted
