import Patterns.AxisFlowSlab
import Patterns.AxisFlowWordRow
import Patterns.SpaceSum

/-!
# Restoring both boundary choices in the original word counts

An ordinary term and a possible boundary term
are evaluated with the same upper dimer index.
The formula includes either value of the orientation bit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ} {M : ℕ} {Z : ℝ} {c : Axis.Center}

theorem slab_row (c : Center) (hz : 0 ≤ z) (i M : ℕ)
    (hr : i+rowShift c=r+1) (hs : i+degreeShift c=s) (hm : (r+1)/2 ≤ M) :
    c.row z i = slab c.p (usable c) s (r+1) M z +
      boundary c*slab c.p (usable c) s r M z := by
  have hb : (c.atWeight z hz).model.boundary = (boundary c:ℝ) := by
    by_cases h : c.base = c.start <;> simp [Family.model,Center.atWeight,boundary,h]
  rw [word_row c hz i,hr,hs,← Space.expansion (c.atWeight z hz).model hb _ _ _ _ _ M hm]
  change Space.series _ _ _ _ _ _ _ z = _
  simp only [Space.series,Space.term,slab,weigh,part,mul_add,sum_add_distrib,mul_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro j _
  ring

theorem join_slabs {A B L L' U U' C C' b : ℝ} (hb : 0 ≤ b)
    (h₁ : A*(L*U) ≤ B*(C*C)) (h₂ : A*(L*U') ≤ B*(C*C'))
    (h₃ : A*(L'*U) ≤ B*(C'*C)) (h₄ : A*(L'*U') ≤ B*(C'*C')) :
    A*((L+b*L')*(U+b*U')) ≤ B*(C+b*C')^2 := by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb,mul_le_mul_of_nonneg_left h₃ hb,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg b)]

end Patterns.Weighted.AxisFlow
