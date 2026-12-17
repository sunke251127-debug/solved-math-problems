import Patterns.DensityDominant

/-! From literal overlapping hits to the positive root of the length matrix. -/

noncomputable section
namespace Patterns.Density
open Weighted Filter Topology

variable {Z : ℝ} (w : Family Z) {x : ℝ}

/-- Sum over all positive lengths at score k+1. -/
def series (k : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, w.words (n+1) (k+1) * x^(n+1)

private lemma empty (m : Model Z) (p r a : ℕ) {s : ℕ} (hs : 0 < s) :
    row m p s 0 r a = 0 := by
  have hz (i : ℕ) : shifted 0 s i = 0 := by
    unfold shifted
    split <;> simp [Nat.choose_eq_zero_of_lt hs]
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hz a
    | 1 => simp [row,hz]
    | j+2 => simp [row,ih j (by omega),ih (j+1) (by omega)]

theorem series_sum (k : ℕ) (hx : 0 < x) (h : x < 1) :
    HasSum (fun n : ℕ => w.words (n+1) (k+1) * x^(n+1))
      (initial (k+1+w.model.degreeShift) w.offset x *
        poly (w.a+w.b) x w.z w.model.boundary (k+1+w.model.rowShift)) := by
  have ht := row_series w.model (w.a+w.b) (k+1+w.model.degreeShift)
    (k+1+w.model.rowShift) w.offset hx h
  have hi := (hasSum_nat_add_iff' 1).mpr ht
  simp only [Finset.sum_range_one,empty _ _ _ _ (show 0 < k+1+w.model.degreeShift by omega),
    zero_mul,sub_zero] at hi
  apply hi.congr_fun
  intro n
  rw [w.words_eq_entry _ _ (by omega)]
  rfl

theorem series_ratio (hx : 0 < x) (h : x < 1) (hz : 0 < w.z) :
    Tendsto (fun k => series w (k+1) x / series w k x) atTop
      (𝓝 (base (w.a+w.b) w.z x)) := by
  have ht := ((poly_ratio w.hp hx h hz w.model.hb).comp
    (tendsto_add_atTop_nat (1+w.model.rowShift))).const_mul (geom x)
  apply ht.congr'
  filter_upwards with k
  unfold series
  rw [(series_sum w (k+1) hx h).tsum_eq, (series_sum w k hx h).tsum_eq]
  simp only [Function.comp_apply]
  rw [show k+1+1+w.model.rowShift = k+(1+w.model.rowShift)+1 by omega,
    show k+1+w.model.rowShift = k+(1+w.model.rowShift) by omega,
    show k+1+1+w.model.degreeShift = k+1+w.model.degreeShift+1 by omega]
  have hg := geom_pos hx h
  have hd := sub_pos.mpr h
  unfold initial
  rw [pow_succ]
  field_simp

end Patterns.Density
