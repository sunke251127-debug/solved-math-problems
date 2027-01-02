import Patterns.AxisFlowPackFiveShort

/-!
# The entire nonnegative ray at the second cutoff

The missing width-five comparison joins the other four cases.
For every nonnegative weight, the lower bound (2−z)/3 is sharp
but is strictly below every admissible finite gap.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_five (hp : c.p=5) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) ⟨by omega,c.hk⟩ hk hz hi
  rw [second_reference hz]
  exact FiveCheck.short_test.forward.gap hp hk hz hi

theorem second_strict (hz : 0 ≤ z) (hc : c.fits 2 1) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  have hp := hc.1
  rcases (show c.p=2 ∨ c.p=3 ∨ c.p=4 ∨ c.p=5 ∨ 6 ≤ c.p by omega) with h|h|h|h|h
  · exact second_two h hz hi
  · exact second_three h hz hi
  · exact second_four h hz hi
  · exact second_five h hz hi
  exact second_six h hz hi

theorem second_unattained (hz : 0 ≤ z) : reference 2 1 z ∉ values 2 1 z := by
  rintro ⟨c,hc,hi,he⟩
  exact (second_strict hz hc hi).ne he

theorem second_ray : valid 2 1 = Set.Ici 0 := FiveCheck.short_test.ray

theorem second_valid (hz : 0 ≤ z) : z ∈ valid 2 1 := by
  rw [second_ray]
  exact hz

theorem second_formula (hz : 0 ≤ z) :
    IsGLB (values 2 1 z) ((2-z)/3) ∧ (2-z)/3 ∉ values 2 1 z := by
  rw [← second_reference hz]
  exact ⟨(second_valid hz).2,second_unattained hz⟩

theorem second_shape : AtMostTwo (valid 2 1) := .inl (.inl second_ray)

theorem universal_after_second : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 →
      (3 ≤ P ∨ 2 ≤ K) → AtMostTwo (valid P K) := by
  rw [universal_remainder]
  constructor
  · exact fun h P K hp hk hu h₁ => h P K hp hk hu (by omega)
  intro h P K hp hk hu hv
  by_cases he : 3 ≤ P ∨ 2 ≤ K
  · exact h P K hp hk hu he
  rw [show P=2 by omega,show K=1 by omega]
  exact second_shape

end Patterns.Weighted.AxisFlow
