import Patterns.AxisFlowAverageScore
import Patterns.AxisFlowArcBlend
import Patterns.AxisFlowSaddlePanel

/-!
# Testing the score with one coefficient integral

The two neighbors appear with reciprocal multipliers.
The real part of this integral is an explicit linear
combination of three counts times a positive power
of the radius. No derivative readings are needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

def testWave (c : Center) (z a b : ℝ) :=
  arcBlend (arcWords c (c.k-1) z) (arcWords c c.k z) (arcWords c (c.k+1) z)
    (-(slotsAt c:ℝ)*a) (2*(slotsAt c:ℝ)-b) (-(slotsAt c:ℝ)/a)

theorem test_value (c : Center) (hz : 0 ≤ z) (hx : 0 < x) (hu : x < 1) (a b : ℝ) :
    (arcScan x c.n (testWave c z a b)).re =
      (-(slotsAt c:ℝ)*a*c.row z (c.k-1) + (2*(slotsAt c:ℝ)-b)*c.row z c.k +
        (-(slotsAt c:ℝ)/a)*c.row z (c.k+1))*x^c.n := by
  have hs := arc_blend (arc_words c (c.k-1) z) (arc_words c c.k z) (arc_words c (c.k+1) z)
    (-(slotsAt c:ℝ)*a) (2*(slotsAt c:ℝ)-b) (-(slotsAt c:ℝ)/a)
  rw [testWave,hs.scan hx hu c.n,original c _ hz,original c _ hz,original c _ hz,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem test_sign {k r l h : ℝ} (hr : 0 < r) (hk : r ≤ k)
    (hb : 0 ≤ b) (ht : b ≤ 1) (ha : 0 < a)
    (hl : 0 ≤ l) (hm : 0 < m) (hh : 0 ≤ h)
    (hc : k*(1-l*h/m^2) ≤ b) (hd : 1/r < d) :
    -r*a*l+(2*r-(b+d))*m+(-r/a)*h < 0 := by
  let u := a*l/m
  let v := h/a/m
  have he : u*v = l*h/m^2 := by
    dsimp [u,v]
    field_simp <;> ring
  have hs := average_score hr hk hb ht (by dsimp [u]; positivity : 0 ≤ u)
    (by dsimp [v]; positivity : 0 ≤ v) (by rw [he]; exact hc)
  have hi := hs.trans_lt (add_lt_add_of_le_of_lt (le_refl b) hd)
  calc
    _ = (2*r*(1-(u+v)/2)-(b+d))*m := by
      dsimp [u,v]
      field_simp <;> ring
    _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hi) hm

end Patterns.Weighted.AxisFlow
