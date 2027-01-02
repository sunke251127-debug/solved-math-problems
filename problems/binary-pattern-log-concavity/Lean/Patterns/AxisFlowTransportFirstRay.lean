import Patterns.AxisFlowTransportFiveBudget

/-!
# The whole nonnegative ray at the first cutoff

The strict estimates are uniform in the word length and score.
The sharp value is approached by finite words but never attained.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

/-- No positive finite center reaches the reference at the first cutoff. -/
theorem first_strict (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  rcases (show c.p ≤ 3 ∨ c.p=4 ∨ c.p=5 ∨ (6 ≤ c.p ∧ c.p ≤ 8) ∨
      c.p=9 ∨ c.p=10 ∨ 11 ≤ c.p by omega) with h|h|h|h|h|h|h
  · exact AxisBand.first_short h hz hi
  · exact first_four_strict h hz hi
  · exact first_five_strict h hz hi
  · exact first_six_strict h.1 h.2 hz hi
  · exact first_nine_strict h hz hi
  · exact first_ten_strict h hz hi
  exact first_eleven_strict h hz hi

theorem first_unattained (hz : 0 ≤ z) : reference 1 1 z ∉ values 1 1 z := by
  rintro ⟨c,_,hi,he⟩
  exact (first_strict hz hi).ne he

theorem first_valid (hz : 0 ≤ z) : z ∈ valid 1 1 :=
  (valid_iff le_rfl le_rfl hz).mpr fun _ _ hi => (first_strict hz hi).le

theorem first_glb (hz : 0 ≤ z) : IsGLB (values 1 1 z) (reference 1 1 z) :=
  (first_valid hz).2

theorem first_ray : valid 1 1 = Set.Ici 0 := by
  ext z
  exact ⟨fun h => h.1,fun hz => first_valid hz⟩

theorem first_shape : AtMostTwo (valid 1 1) := .inl (.inl first_ray)

theorem universal_remainder : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 →
      3 ≤ P+K → AtMostTwo (valid P K) := by
  rw [universal_below]
  constructor
  · exact fun h P K hp hk hu _ => h P K hp hk hu
  intro h P K hp hk hu
  by_cases he : 3 ≤ P+K
  · exact h P K hp hk hu he
  rw [show P=1 by omega,show K=1 by omega]
  exact first_shape

end Patterns.Weighted.AxisFlow
