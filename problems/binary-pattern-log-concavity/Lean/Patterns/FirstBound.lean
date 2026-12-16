import Patterns.FirstWords
import Patterns.WeightedThreeAll

/-! For a two-run pattern of any length ≥ 3, at score one both
scalings strictly dominate their sharp limits on the entire support. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Family

variable (w : Family)

private theorem first_algebra (a b c x y z t : ℝ) (hb : 0 < b) (hy : 0 < y)
    (h : y^2*(t+1)*(a*c) < t*x*z*b^2) :
    1+t*(y^2-x*z)/y^2 < (t+1)*(1-a*c/b^2) := by
  field_simp
  linarith only [h]

theorem first_bound (useDegree : Bool) (n : ℕ) (hn : 1 ≤ n) (hi : 0 < w.words n 1) :
    column w.model (w.correction useDegree) 1 < w.gap useDegree n 1 := by
  rcases w.hp.eq_or_lt with h | h
  · exact w.weighted_three_column_bound h.symm useDegree n 1 hn le_rfl hi
  have hh := first_algebra _ _ _ _ _ _ _ hi (mass_pos w.model _)
    (sub_pos.mp (First.positive w h n hn hi))
  unfold column gamma gap correction scale
  rw [det_eq w.model 1 le_rfl]
  norm_num
  cases useDegree
  · simp only [Bool.false_eq_true, if_false]
    have hh' := mul_lt_mul_of_pos_left hh
      (show 0 < (2:ℝ)/(2+w.model.degreeShift) by positivity)
    rw [← mul_assoc, show (1:ℝ)+w.model.degreeShift+1 =
      2+w.model.degreeShift by ring, div_mul_cancel₀ _ (by positivity)] at hh'
    norm_num
    exact hh'
  · norm_num
    exact hh

theorem first_sInf (useDegree : Bool) :
    sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ 0 < w.words n 1 ∧ x = w.gap useDegree n 1} =
      column w.model (w.correction useDegree) 1 := by
  have hv : 0 < mass w.model (1+w.model.rowShift) /
      ((1+w.model.degreeShift).factorial : ℝ) := by
    apply div_pos (mass_pos _ _)
    exact_mod_cast Nat.factorial_pos _
  have near (x : ℝ) (hx : column w.model (w.correction useDegree) 1 < x) :
      ∃ n, 1 ≤ n ∧ 0 < w.words n 1 ∧ w.gap useDegree n 1 < x := by
    obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop 1).and
      (((w.words_leading 1).eventually_const_lt hv).and
        ((w.gap_tendsto useDegree 1 le_rfl).eventually_lt_const hx))).exists
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ⟨n,hn,(div_pos_iff_of_pos_right (pow_pos hpos _)).mp hi,hg⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,hn,hi,_⟩ := near _ (lt_add_one _)
    exact ⟨_,n,hn,hi,rfl⟩
  · rintro _ ⟨n,hn,hi,rfl⟩
    exact (w.first_bound useDegree n hn hi).le
  · intro x hx
    obtain ⟨n,hn,hi,hg⟩ := near _ hx
    exact ⟨_,⟨n,hn,hi,rfl⟩,hg⟩

end Patterns.Weighted.Family
