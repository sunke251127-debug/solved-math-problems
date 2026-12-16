import Patterns.BesselPoisson

/-! Full two-reference classification for the quadratic family.
Columns two and three of the conditional mean force the same Bessel
shape and the same scale, or two Poisson references. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {x y d e : ℝ}

private def discrepancy (x y : ℝ) (f g : Coeffs) (k : ℕ) :=
  (x+y)*convolve (moment f) g k-(k:ℝ)*x*convolve f g k

private theorem balanced (hx : 0 < x) (hy : 0 < y)
    (hd : 0 ≤ d) (hu : d < 1) (he : 0 ≤ e) (hv : e < 1)
    (h : GlobalClosed (law x d) (law y e)) (k : ℕ) :
    discrepancy x y (law x d) (law y e) k=0 := by
  have hf := law_pos hx hd hu
  have hg := law_pos hy he hv
  have hh := h.mean hf hg k
  have ht : splitMean (law x d) (law y e) 1=x/(x+y) := by
    norm_num [splitMean,convolve,sum_range_succ,moment,law_first _ hu,law_first _ hv,
      show law x d 0=1 from rfl,show law y e 0=1 from rfl]
    ring_nf
  rw [ht,splitMean,← mul_div_assoc,div_eq_div_iff (positive_conv hf hg _).ne'
    (by positivity)] at hh
  unfold discrepancy
  linarith only [hh]

private theorem two_discrepancy (x y : ℝ) (hu : d < 1) (hv : e < 1) :
    discrepancy x y (law x d) (law y e) 2=x*y*(y*e-x*d) := by
  norm_num [discrepancy,convolve,sum_range_succ,moment,law_first _ hu,law_first _ hv,
    law_second _ hu,law_second _ hv,show law x d 0=1 from rfl,show law y e 0=1 from rfl]
  ring

private theorem three_discrepancy (x y : ℝ) (hd : 0 ≤ d) (hu : d < 1)
    (he : 0 ≤ e) (hv : e < 1) :
    discrepancy x y (law x d) (law y e) 3 -
      (x+y)*discrepancy x y (law x d) (law y e) 2 =
      2*x*y*((x*d)^2/(1+d)-(y*e)^2/(1+e)) := by
  rw [two_discrepancy x y hu hv]
  norm_num [discrepancy,convolve,sum_range_succ,moment,law_first _ hu,law_first _ hv,
    law_second _ hu,law_second _ hv,law_third _ hd hu,law_third _ he hv,
    show law x d 0=1 from rfl,show law y e 0=1 from rfl]
  field_simp
  ring

theorem quadratic_rigidity (hx : 0 < x) (hy : 0 < y)
    (hd : 0 ≤ d) (hu : d < 1) (he : 0 ≤ e) (hv : e < 1)
    (h : GlobalClosed (law x d) (law y e)) :
    d=e ∧ (d=0 ∨ x=y) := by
  have hz := balanced hx hy hd hu he hv h
  have h₂ := two_discrepancy x y hu hv
  rw [hz] at h₂
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp h₂.symm).resolve_left (mul_pos hx hy).ne')
  have h₃ := three_discrepancy x y hd hu he hv
  rw [hz,hz,mul_zero,sub_zero,ha] at h₃
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp h₃.symm).resolve_left (by positivity))
  rcases hd.eq_or_lt with hd|hd
  · rw [← hd,mul_zero] at ha
    exact ⟨hd.symm.trans ((mul_eq_zero.mp ha).resolve_left hy.ne').symm,Or.inl hd.symm⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)] at hb
    have heq := mul_left_cancel₀ (pow_pos (mul_pos hx hd) 2).ne' hb
    have he' : d=e := by linarith only [heq]
    rw [← he'] at ha
    exact ⟨he',Or.inr (mul_right_cancel₀ hd.ne' ha.symm)⟩

theorem quadratic_iff (hx : 0 < x) (hy : 0 < y)
    (hd : 0 ≤ d) (hu : d < 1) (he : 0 ≤ e) (hv : e < 1) :
    GlobalClosed (law x d) (law y e) ↔ d=e ∧ (d=0 ∨ (x=y ∧ d ≤ 2/5)) := by
  constructor
  · intro h
    obtain ⟨rfl,ht⟩ := quadratic_rigidity hx hy hd hu he hv h
    refine ⟨rfl,?_⟩
    rcases hd.eq_or_lt with hh|hh
    · exact Or.inl hh.symm
    · obtain rfl := ht.resolve_left hh.ne'
      exact Or.inr ⟨rfl,(law_self hx hh hu).mp h⟩
  · rintro ⟨rfl,h|⟨rfl,h⟩⟩
    · subst d
      exact poisson_closed hx hy
    · rcases hd.eq_or_lt with hh|hh
      · rw [← hh]; exact poisson_closed hx hx
      · exact (law_self hx hh hu).mpr h

end Patterns.Relative
