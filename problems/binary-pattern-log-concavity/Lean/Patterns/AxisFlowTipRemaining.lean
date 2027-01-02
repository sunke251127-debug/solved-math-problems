import Patterns.AxisFlowTipQuartic

/-!
# Omitting the two newly settled cutoffs

At minimum width one only cutoffs four and above remain.
The previous exclusions for width two and for very large
cutoffs are retained.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

theorem universal_after_third : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 →
      (3 ≤ P ∨ (P=2 ∧ 2 ≤ K) ∨ 4 ≤ K) → AtMostTwo (valid P K) := by
  rw [universal_after_second]
  constructor
  · exact fun h P K hp hk hu h₁ => h P K hp hk hu (by omega)
  intro h P K hp hk hu hv
  by_cases he : 3 ≤ P ∨ (P=2 ∧ 2 ≤ K) ∨ 4 ≤ K
  · exact h P K hp hk hu he
  rw [show P=1 by omega]
  exact Third.shape (by omega) (by omega)

end Patterns.Weighted.AxisFlow
