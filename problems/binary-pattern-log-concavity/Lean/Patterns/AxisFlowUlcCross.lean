import Patterns.AxisFlowUlcWedge

/-!
# The product of two cubic corrections

The order-two convolution inequality cancels the two central shifts
and leaves a square. The pure translation uses the adjacent minor of the
original smoothed sequence, including its first two boundary indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.wedge_cross (h : HitBase f) (d s t : ℕ) :
    (hitWedge d ⊛ hitWedge d ⊛ hitPile f s) (d+(d+t)) * hitPile f (s+4) t ≤
      (hitWedge d ⊛ hitPile f (s+2)) (d+t)^2 := by
  have hc := crossed (wedge_order (le_refl d)) (h.wedge (le_refl d) s) (d+(d+t))
  simp only [lag_left,lag_right,lag_add,ramp_pile] at hc
  rw [Length.swap hitRamp (hitWedge d),ramp_pile,← sq] at hc
  exact hc

theorem HitBase.adj_prior (h : HitBase f) (t : ℕ) :
    prior (prior f) t * f t ≤ prior f t ^ 2 := by
  cases t with
  | zero => simp [prior]
  | succ t =>
    have he := h.kernel.cross t (t+1) 1 (by omega)
    rw [sq]
    exact he

theorem lag_one (d t : ℕ) (f : Coeffs) : hitLag (d+1) f (d+t) = prior f t := by
  rw [← lag_twice,lag_add,lag_succ 0,lag_zero]

theorem square_at (f : Coeffs) (d s t : ℕ) :
    (hitSquare d ⊛ hitPile f (s+2)) (d+t) =
      ((d:ℝ)+2)^2*prior (hitPile f (s+2)) t + (hitWedge d ⊛ hitPile f s) (d+t) := by
  rw [square_pile,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lag_one]

theorem prior_lag_one (d t : ℕ) (f : Coeffs) :
    prior (hitLag (d+1) f) (d+t) = prior (prior f) t := by
  rw [← lag_succ,← lag_twice d 2,lag_add,lag_succ 1,lag_succ 0,lag_zero]

theorem prior_linear (x : ℝ) (f g : Coeffs) (t : ℕ) :
    prior (x • f + g) t = x*prior f t + prior g t := by
  cases t <;> simp [prior]

end Patterns.Weighted.AxisFlow
