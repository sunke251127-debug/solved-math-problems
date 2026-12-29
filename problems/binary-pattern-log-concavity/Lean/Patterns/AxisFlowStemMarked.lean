import Patterns.AxisFlowStemBasic

/-!
# The boundary contribution in an odd row

The product of the two endpoint terms is at most one
quarter of the square of their sum. Together with the
multiplicity i+1 this covers the loss for every weight
at least one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem marked_error (he : m.boundary=1) (hz : 1 ≤ m.z)
    (hk : k ≤ 2*i+1) (hi : 2*i ≤ k+1) (n : ℕ) :
    -(m.z-1)*fixed m n (2*i+1) k^2 ≤
      2*(k:ℝ)*(fixed m n (2*i+1) k^2-fixed m n (2*i) k*fixed m n (2*i+2) k) := by
  have hx := Fibre.shift_nn n k i
  have hy := Fibre.shift_nn n k (i+1)
  have h := marked_loss he hi n
  have ha := odd_boundary he n k i
  have hw := m.hz
  have hr : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hk
  have ht : 2*(k:ℝ) ≤ 4*((i:ℝ)+1) := by linarith
  apply Fibre.pay_defect (sub_nonneg.mpr hz) (by positivity) ht (mul_nonneg hx hy) h (sq_nonneg _)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ha 2)
  linarith only [sq_nonneg (m.z^i*(shifted n k i-((i:ℝ)+1)*shifted n k (i+1)))]

theorem marked (he : m.boundary=1) (hz : 1 ≤ m.z) (ht : 1 ≤ t)
    (hk : k ≤ 2*i+1) (hi : 2*i ≤ k+1) (hu : 0 < fixed m n (2*i+1) k)
    (hd : ((k:ℝ)+1)*((t:ℝ)+1)*(fixed m n (2*i) (k-1)*fixed m n (2*i+2) (k+1)) ≤
      (k:ℝ)*t*(fixed m n (2*i) k*fixed m n (2*i+2) k)) :
    Third.target m.z < ((k:ℝ)+1)*(1-
      fixed m n (2*i) (k-1)*fixed m n (2*i+2) (k+1)/fixed m n (2*i+1) k^2) :=
  marked_gain hz hu
    (drop_room ht (mul_nonneg (fixed_nn _ _ _ _) (fixed_nn _ _ _ _)) hd)
    (marked_error he hz hk hi n)

end Stem

end Patterns.Weighted.AxisFlow
