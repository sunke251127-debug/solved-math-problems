import Patterns.RunFactor

/-! Quantitative long-row margin and its asymptotically exact first term. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Family
variable (w : Family)

theorem slopeFactor_pos (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    0 < w.slopeFactor useDegree k := by
  unfold slopeFactor scale correction
  apply mul_pos _ (w.weightFactor_pos k hk)
  split <;> positivity

theorem slopeFactor_eq (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    w.slopeFactor useDegree k =
      (if useDegree then (k:ℝ)+w.model.degreeShift else k) + 1 -
      column w.model (w.correction useDegree) k := by
  unfold slopeFactor weightFactor column gamma
  rw [det_eq _ k hk]
  have hm := mass_pos w.model (k+w.model.rowShift)
  unfold scale correction
  cases useDegree <;> simp only [Bool.false_eq_true, if_false, if_true] <;> field_simp <;> ring

def leadingGain (hp : 2 ≤ w.a+w.b) (k : ℕ) : ℝ :=
  (w.process hp).first (k-1+w.model.rowShift) (k-1+w.model.degreeShift)

theorem gain_lower (hp : 2 ≤ w.a+w.b) (k : ℕ) :
    (w.a:ℝ)+w.b+1 ≤ w.leadingGain hp k := by
  have h := (w.process hp).drift_gain _ _ (w.shifts (k-1)).2
  change ((w.a+w.b:ℕ):ℝ)+1 ≤ w.leadingGain hp k at h
  simpa only [Nat.cast_add] using h

theorem long_correction (hp : 2 ≤ w.a+w.b) (useDegree : Bool) (n k : ℕ) (hk : 1 ≤ k)
    (hn : w.longStart k ≤ n) :
    let t := ((n-w.offset:ℕ):ℝ)⁻¹
    let margin := w.leadingGain hp k*t -
      (w.process hp).budget (k-1+w.model.degreeShift)*t^2
    t/2 ≤ margin ∧ column w.model (w.correction useDegree) k +
      w.slopeFactor useDegree k * margin ≤ w.gap useDegree n k := by
  have hh := ((w.process hp).long_zone _ _ _ (w.shifts (k-1)).1
      (w.process_size hp n k hk hn)).correction (w.shifts (k-1)).2
  refine ⟨hh.1,?_⟩
  rw [add_comm, ← le_sub_iff_add_le, w.factorization hp useDegree n k hk hn]
  exact mul_le_mul_of_nonneg_left hh.2 (w.slopeFactor_pos useDegree k hk).le

theorem long_rate (hp : 2 ≤ w.a+w.b) (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (n:ℝ)*(w.gap useDegree n k -
      column w.model (w.correction useDegree) k)) atTop
      (𝓝 (w.slopeFactor useDegree k * w.leadingGain hp k)) := by
  have hs : Tendsto (fun n : ℕ => n-w.offset) atTop atTop := by
    apply tendsto_atTop.2
    intro l
    filter_upwards [eventually_ge_atTop (l+w.offset)] with n hn
    exact Nat.le_sub_of_add_le hn
  have ht := (((w.process hp).relative_limit _ _ (w.shifts (k-1)).1).comp hs).const_mul
    (w.slopeFactor useDegree k)
  have hh := ((w.gap_tendsto useDegree k hk).sub_const
    (column w.model (w.correction useDegree) k)).const_mul (w.offset:ℝ)
  rw [sub_self, mul_zero] at hh
  have he := ht.add hh
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (w.longStart k)] with n hn
  have ho : w.offset ≤ n := (Nat.le_add_right _ _).trans hn
  simp only [Function.comp_apply, w.factorization hp useDegree n k hk hn, Nat.cast_sub ho]
  ring

end Patterns.Weighted.Family
