import Patterns.WideFifth

/-! Sign test on the first four fixed-column limits. The Boolean selects
positive versus nonnegative in order to cover the boundary without changing formulas. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

def passes (strict : Bool) (x : ℝ) := if strict then 0 < x else 0 ≤ x

theorem passes_min (strict : Bool) (x y : ℝ) :
    passes strict (min x y) ↔ passes strict x ∧ passes strict y := by
  cases strict <;> simp [passes]

theorem passes_of_pos {x : ℝ} (strict : Bool) (h : 0 < x) : passes strict x := by
  cases strict <;> simp [passes, h, h.le]

theorem passes_nn {x : ℝ} {strict : Bool} (h : passes strict x) : 0 ≤ x := by
  cases strict with
  | true => exact le_of_lt h
  | false => exact h

theorem passes_numerator (strict : Bool) (k : ℕ) :
    passes strict (gamma m k) ↔ passes strict (numerator m k) := by
  cases strict
  · exact gamma_nn_iff m k
  · exact gamma_pos_iff m k

theorem type_I_gate (strict : Bool) (he : m.boundary=1) (hs : m.rowShift=1)
    (hd : m.degreeShift=0) :
    ((passes strict (gamma m 1) ∧ passes strict (gamma m 2)) ∧
      passes strict (gamma m 3) ∧ passes strict (gamma m 4)) ↔
      passes strict (thirdTest m.p m.z 2) := by
  have h₂ : numerator m 2 = thirdTest m.p m.z 2 := by
    rw [third_eq m he 2 (by omega),hd]; norm_num
  rw [passes_numerator m strict 2, h₂]
  refine ⟨fun h => h.1.2,fun h => ⟨⟨passes_of_pos _ ?_,h⟩,passes_of_pos _ ?_,?_⟩⟩
  · exact even_initial_pos m he 1 (by norm_num [hd]) (by omega)
  · exact even_initial_pos m he 3 (by norm_num [hd]) (by omega)
  · exact passes_of_pos _ (fifth_pos m he hs hd (passes_nn h))

theorem type_II_gate (strict : Bool) (he : m.boundary=1) (hs : m.rowShift=0)
    (hd : m.degreeShift=0) :
    ((passes strict (gamma m 1) ∧ passes strict (gamma m 2)) ∧
      passes strict (gamma m 3) ∧ passes strict (gamma m 4)) ↔
      passes strict (min ((m.p+1)*(m.p+2)-m.z) (thirdTest m.p m.z 3)) := by
  have h₃ : numerator m 3 = thirdTest m.p m.z 3 := by
    rw [third_eq m he 3 (by omega),hd]; norm_num
  have h₂ := passes_of_pos strict (even_initial_pos m he 2 (by norm_num [hd]) (by omega))
  have h₄ := passes_of_pos strict (even_initial_pos m he 4 (by norm_num [hd]) (by omega))
  rw [passes_numerator m strict 1, first_eq m he hs hd, passes_numerator m strict 3,
      h₃, passes_min]
  simp only [h₂,h₄,and_true]

theorem equal_start_gate (strict : Bool) (he : m.boundary=0) (hs : m.rowShift=0) :
    (passes strict (gamma m 1) ∧ passes strict (gamma m 2)) ↔
      passes strict (m.p^2 - (1+(m.degreeShift:ℝ))*m.z) := by
  have h₁ : numerator m 1 = m.p^2 - (1+(m.degreeShift:ℝ))*m.z := by
    norm_num [numerator, det, mass, he, hs]
    ring
  have h₂ : 0 ≤ det m 2 := by
    norm_num [det,he,hs]
    nlinarith only [sq_nonneg m.z]
  have hh := passes_of_pos strict (zero_lt_one.trans_le (gamma_order' m 2 h₂))
  rw [passes_numerator m strict 1, h₁, and_iff_left hh]

end Patterns.Weighted
