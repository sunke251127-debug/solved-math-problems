import Patterns.AxisFlowUlcCross

/-!
# The only uncancelled term after two shifts

Apply the linear decomposition twice. The two mixed products
are equal after commuting the factors. The pure translation and
the pure cubic product each contribute a nonpositive difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_distrib (f g H : Coeffs) (x : ℝ) :
    f ⊛ (x • g + H) = x • (f ⊛ g) + f ⊛ H := by
  rw [Length.comm,Length.add_left,hit_scale,Length.comm g,Length.comm H]

theorem square_twice (f : Coeffs) (d s t : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ hitPile f (s+4)) (d+(d+t)) =
      ((d:ℝ)+2)^4 * prior (prior (hitPile f (s+4))) t +
      2*((d:ℝ)+2)^2 * prior (hitWedge d ⊛ hitPile f (s+2)) (d+t) +
      (hitWedge d ⊛ hitWedge d ⊛ hitPile f s) (d+(d+t)) := by
  rw [square_pile f d (s+2),hit_distrib,lag_right,Length.swap (hitSquare d) (hitWedge d),
    square_pile f d s,hit_distrib,lag_right]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lag_one]
  rw [square_pile f d (s+2),prior_linear,prior_lag_one]
  ring

theorem HitBase.mixed (h : HitBase f) (d s t : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ hitPile f (s+4)) (d+(d+t)) * hitPile f (s+4) t -
       (hitSquare d ⊛ hitPile f (s+4)) (d+t)^2 ≤
    2*((d:ℝ)+2)^2 * (prior (hitWedge d ⊛ hitPile f (s+2)) (d+t) * hitPile f (s+4) t -
      (hitWedge d ⊛ hitPile f (s+2)) (d+t) * prior (hitPile f (s+4)) t) := by
  rw [square_twice,square_at f d (s+2)]
  linarith only [h.wedge_cross d s t,
    mul_le_mul_of_nonneg_left ((h.smooth (s+4)).adj_prior t)
      (show (0:ℝ) ≤ ((d:ℝ)+2)^4 by positivity)]

end Patterns.Weighted.AxisFlow
