import Patterns.AxisFlowTransportMoveBudget

/-!
# The polynomial test for the cost of one move

Only the previous-entry ratio remains to be bounded. The
factors involving the width and length are explicit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def moveTest (p k q t : ℕ) (A L : ℝ) : Prop :=
  ((k:ℝ)+1)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+p+1)^2 ≤
    A*L*((t:ℝ)+1)*(t+2)*((t:ℝ)+p-1)*((t:ℝ)+p)

theorem move_test (hp : 2 ≤ p) (he : moveTest p k q t A (prevRate p s q t)) :
    moveCost t ((p:ℝ)-2) ≤ fullCost p k s q t A := by
  have hx : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hp)
  rw [moveCost,fullCost,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold moveTest at he
  linarith only [he]

end Patterns.Weighted.AxisFlow
