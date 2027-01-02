import Patterns.ManyRootsIntervals

/-!
# A sign test for an upward quadratic

At any negative sample between zero and infinity the linear
coefficient is negative. Reflection of zero around the vertex
then gives an explicit second positive endpoint.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots

variable {A B C y : ℝ}

theorem quadratic_test (hA : 0 < A) (hy : 0 < y) (h₀ : 0 < poly2 A B C 0)
    (h₁ : poly2 A B C y < 0) :
    ∃ a b : ℝ, 0 < a ∧ a < y ∧ y < b ∧
      ∀ z, poly2 A B C z = A*(z-a)*(z-b) := by
  have hC : 0 < C := by simpa [poly2] using h₀
  have hx : A*y+B < 0 := by
    by_contra! hu
    exact (not_le.mpr h₁) (add_nonneg (mul_nonneg hu hy.le) hC.le)
  have hu : y < -B/A := (lt_div_iff₀ hA).mpr (by linarith only [hx])
  have hv : 0 < poly2 A B C (-B/A) := by
    rw [poly2,mul_div_cancel₀ _ hA.ne',neg_add_cancel,zero_mul,zero_add]
    exact hC
  obtain ⟨a,ha,b,hb,h⟩ := two_intervals hy hu h₀ h₁ hv
  exact ⟨a,b,ha.1,ha.2,hb.1,h⟩

theorem determinant_form (L c M b U z : ℝ) :
    (M+b*z)^2-(L+c*z)*U = poly2 (b^2) (2*M*b-c*U) (M^2-L*U) z := by
  unfold poly2
  ring

theorem determinant_test {L c M b U : ℝ} (hb : 0 < b) (hM : 0 < M)
    (h₀ : 0 < M^2-L*U) (h₁ : 4*M^2*b < (L*b+c*M)*U) :
    ∃ s t : ℝ, 0 < s ∧ s < M/b ∧ M/b < t ∧
      ∀ z, (M+b*z)^2-(L+c*z)*U = b^2*(z-s)*(z-t) := by
  have h : poly2 (b^2) (2*M*b-c*U) (M^2-L*U) (M/b) < 0 := by
    rw [← determinant_form,mul_div_cancel₀ _ hb.ne']
    apply lt_of_mul_lt_mul_right _ hb.le
    rw [zero_mul]
    calc
      _ = 4*M^2*b - (L*b+c*M)*U := by field_simp <;> ring
      _ < 0 := sub_neg.mpr h₁
  obtain ⟨s,t,hs,hst,ht,he⟩ := quadratic_test (sq_pos_of_pos hb) (div_pos hM hb)
    (by simpa [poly2] using h₀) h
  exact ⟨s,t,hs,hst,ht,fun z => (determinant_form L c M b U z).trans (he z)⟩

end Patterns.Weighted.ManyRoots
