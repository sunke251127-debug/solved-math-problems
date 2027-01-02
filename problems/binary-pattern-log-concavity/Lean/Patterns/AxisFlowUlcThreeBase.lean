import Patterns.AxisFlowUlcSharpShift
import Patterns.AxisFlowUlcPower

/-!
# The last short case has exactly four free coordinates

Write U^4 as a product of two ramps. The lower factor remaining
after the second decomposition is now a point mass, so the pure
cubic product follows directly from the crossed inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def threePile : Coeffs := boxes 1 3 0

theorem three_base : HitBase threePile := by
  have he := (power_base (p:=1) le_rfl 0).smooth 3
  rw [power_pile] at he
  exact he

theorem ramp_two : hitRamp ⊛ hitRamp = threePile := by
  have he := ramp_pile (hitPower 1 0) 1
  rw [power_pile,power_pile] at he
  exact he

theorem wedge_bare (d t : ℕ) :
    (hitWedge d ⊛ hitWedge d) (d+(d+t)) * threePile t ≤
      (hitWedge d ⊛ hitRamp) (d+t)^2 := by
  have he := crossed (wedge_order (le_refl d)) (wedge_order (le_refl d)) (d+(d+t))
  simp only [lag_left,lag_right,lag_add,ramp_two] at he
  rw [Length.comm hitRamp (hitWedge d),← sq] at he
  exact he

theorem three_split (d : ℕ) :
    hitSquare d ⊛ threePile = (((d:ℝ)+2)^2) • hitLag (d+1) threePile + hitWedge d ⊛ hitRamp := by
  rw [← ramp_two,← Length.assoc,wedge_product,Length.add_left,hit_scale,lag_left]

theorem three_at (d t : ℕ) :
    (hitSquare d ⊛ threePile) (d+t) =
      ((d:ℝ)+2)^2*prior threePile t + (hitWedge d ⊛ hitRamp) (d+t) := by
  rw [three_split,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lag_one]

theorem three_prior (d t : ℕ) :
    prior (hitSquare d ⊛ threePile) (d+t) =
      ((d:ℝ)+2)^2*prior (prior threePile) t + prior (hitWedge d ⊛ hitRamp) (d+t) := by
  rw [three_split,prior_linear,prior_lag_one]

end Patterns.Weighted.AxisFlow
