import Patterns.FiniteAxisRows
import Patterns.FiniteAxisSign

/-!
# Clear the center denominator and compare with the constant branch

Keep the squared mass and the gap numerator separate, so the same
observation can be used for several different cutoffs.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly
open Axis

structure Ratio where
  den : Coeff
  num : Coeff

def observation (b u : Bool) (p n k : ℕ) : Ratio :=
  let f := counts b u p n
  let sq := mul (f k) (f k)
  let cross := mul (f (k-1)) (f (k+1))
  ⟨sq,add (times ((↑(k+1) : ℤ)) sq) (times (-(↑(k+1) : ℤ)) cross)⟩

def encode (c : Center) := observation c.base c.start c.p c.n c.k

def flat (K : ℕ) (q : Ratio) : Coeff :=
  add (times ((↑(K+1) : ℤ)) q.den) (times (-(↑(K+2) : ℤ)) q.num)

variable {z : ℝ} {c : Center}

theorem den_value (hz : 0 ≤ z) (c : Center) :
    value z (encode c).den = c.row z c.k ^ 2 := by
  simp only [encode,observation,value_mul,value_counts c hz,sq]

theorem num_value (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    value z (encode c).num = c.gap z * (c.row z c.k)^2 := by
  simp only [encode,observation,value_add,value_times,value_mul,value_counts c hz,
    Center.gap]
  push_cast
  field_simp
  ring

theorem flat_value (hz : 0 ≤ z) (hi : 0 < c.row z c.k) (K : ℕ) :
    value z (flat K (encode c)) =
      (scale 1 K - c.gap z) * ((K:ℝ)+2) * (c.row z c.k)^2 := by
  rw [flat,value_add,value_times,value_times,den_value hz,num_value hz hi]
  unfold scale
  push_cast
  rw [show (K:ℝ)+1+1=K+2 by ring]
  field_simp
  ring

theorem flat_iff (hz : 0 ≤ z) (hi : 0 < c.row z c.k) (K : ℕ) :
    0 < value z (flat K (encode c)) ↔ c.gap z < scale 1 K := by
  rw [flat_value hz hi,mul_pos_iff_of_pos_right (sq_pos_of_pos hi),
    mul_pos_iff_of_pos_right (by positivity : (0:ℝ)<K+2),sub_pos]

end Patterns.Weighted.FiniteAxis.IntPoly
