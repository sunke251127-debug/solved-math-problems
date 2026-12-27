import Patterns.WeightedRows

/-!
# The even boundary coefficient

When the row length is even and the boundary correction is present,
the penultimate coefficient receives four contributions. Clearing
its positive denominators gives a polynomial whose sign is explicit
after shifting the half length by one.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

def cleared (l s w : ℝ) :=
  l*(l+1)*w*(s+1)*(w+1)*(w+2) + 2*l*(s+w)*(s+1)*(w+1)*(w+2) -
    s*w*(l*(l+1)*(w-1)*(w+2)+(s+w+1)*(s+w)+l*(s+w)*(w+2)+
      (l+1)*(s+w+1)*(w-1))

theorem matrix_zero (x w : ℝ) :
    cleared (x+1) (2*(x+1)) w =
    (24+60*w+18*w^2) +
    (64+132*w+33*w^2+1*w^3)*x +
    (56+92*w+19*w^2+1*w^3)*x^2 +
    (16+20*w+4*w^2)*x^3 := by
  unfold cleared
  ring

theorem matrix_one (x w : ℝ) :
    cleared (x+1) (2*(x+1)-1) w =
    (8+32*w+18*w^2+2*w^3) +
    (32+92*w+33*w^2+1*w^3)*x +
    (40+80*w+17*w^2+1*w^3)*x^2 +
    (16+20*w+4*w^2)*x^3 := by
  unfold cleared
  ring

theorem cleared_pos {l s w : ℝ} (hl : 1 ≤ l) (hw : 0 ≤ w)
    (hs : s=2*l ∨ s=2*l-1) : 0 < cleared l s w := by
  obtain ⟨x,hx,rfl⟩ : ∃ x, 0 ≤ x ∧ l=x+1 := ⟨l-1,sub_nonneg.mpr hl,by ring⟩
  rcases hs with rfl|rfl
  · rw [matrix_zero]
    positivity
  rw [matrix_one]
  positivity

theorem boundary_sign {l s w : ℝ} (hl : 1 ≤ l) (hw : 0 ≤ w)
    (hs : s=2*l ∨ s=2*l-1) :
    0 < l*(l+1)*w/(s+w)+2*l -
      s*w/((s+1)*(w+1)) * (l*(l+1)*(w-1)/(s+w) + (s+w+1)/(w+2) + l +
        (l+1)*(s+w+1)*(w-1)/((s+w)*(w+2))) := by
  have hs' : 0 < s := by rcases hs with rfl|rfl <;> linarith
  have hp := cleared_pos hl hw hs
  let b := (s+w)*(s+1)*(w+1)*(w+2)
  have hb : 0 < b := by unfold b; positivity
  apply lt_of_mul_lt_mul_right _ hb.le
  rw [zero_mul]
  convert hp using 1
  unfold b cleared
  field_simp
  <;> ring

end Patterns.Weighted.DimerSign
