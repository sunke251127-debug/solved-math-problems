import Patterns.AxisFlowTransportJoined

/-!
# Normalization of the reverse excess by the hit distance

The unused slot counts differ by at least one and by at most three
per changed hit. These two inequalities absorb both multiplicities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.upper_cost (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    let X := ((r-2*i:ℕ):ℝ)+1
    let Y := ((w-2*j:ℕ):ℝ)+1
    (upperFactor X Y ((k:ℝ)+1)-1)^2 ≤
      ((i:ℝ)-j)^2*reverseCost k (r-2*i)*upperFactor X Y ((k:ℝ)+1) := by
  intro X Y
  have hw := F.right_le
  have hl := F.near
  have hu := F.near'
  have hj := F.lt
  have hx : 0 < X := by unfold X; positivity
  have hy : X+1 ≤ Y := by
    unfold X Y
    exact_mod_cast (show r-2*i+1+1 ≤ w-2*j+1 by omega)
  have he : X+Y ≤ 2*((k:ℝ)+1) := by
    have hu' := F.left_le
    unfold X Y
    exact_mod_cast (show r-2*i+1+(w-2*j+1) ≤ 2*(k+1) by omega)
  have hd : Y-X ≤ 3*((i:ℝ)-j) := by
    have h : Y+3*j ≤ X+3*i := by
      unfold X Y
      exact_mod_cast (show w-2*j+1+3*j ≤ r-2*i+1+3*i by omega)
    linarith only [h]
  have hh := joined_cost hx hy (by positivity : 0 < (k:ℝ)+1) he hd
  unfold reverseCost
  rw [show ((r-2*i:ℕ):ℝ)+2=X+1 by unfold X; ring]
  exact hh

end Patterns.Weighted.AxisFlow
