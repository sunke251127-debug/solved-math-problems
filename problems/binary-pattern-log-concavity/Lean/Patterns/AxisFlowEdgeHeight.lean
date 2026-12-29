import Patterns.AxisFlowEdgeLength
import Patterns.AxisFlowEdgeRemote

/-!
# Lower bound on the scaled radius at remote exits

At most quadratic growth of the activity is absorbed
by two extra powers of the radius. Six further powers
make the remaining factor less than one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem SaddleAt.remote_length (h : SaddleAt c z x) (hp : 18 ≤ c.p)
    (hu : c.p ≤ 54) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 < z) (ht : z ≤ 4*(c.k:ℝ)^2)
    (hm : (slotsAt c:ℝ)*x ≤ 3000000000000) :
    c.n ≤ 2*c.k+10000000000000 := by
  have hx := h.1.1
  have hr : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  have hl : (c.k:ℝ)*x ≤ 3000000000000 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (slot_range c).1) hx.le).trans hm
  have hb : x ≤ 1/100000 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hr hx.le]
  have hs : (c.p:ℝ) ≤ 54 := by exact_mod_cast hu
  have he : 6*z*(c.p:ℝ)*x^(c.p-3) ≤ 1 := by
    calc
      _ ≤ 6*(4*(c.k:ℝ)^2)*54*x^8 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hs
          (by positivity) (by positivity))
          (pow_le_pow_of_le_one hx.le h.1.2.le (by omega)) (by positivity) (by positivity)
      _ = 1296*((c.k:ℝ)*x)^2*x^6 := by ring
      _ ≤ 1296*(3000000000000:ℝ)^2*(1/100000)^6 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
          (by norm_num)) (pow_le_pow_left₀ hx.le hb 6) (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have h₁ := h.edge_length (edge_speed (by omega) hx (hb.trans (by norm_num)) hz he) hm
  exact_mod_cast (show (c.n:ℝ) ≤ 2*(c.k:ℝ)+10000000000000 by linarith only [h₁])

end Patterns.Weighted.AxisFlow
