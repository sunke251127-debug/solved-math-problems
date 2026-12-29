import Patterns.AxisFlowFibreSpread

/-!
# Cassini recurrence at fixed degree

The signed endpoint is kept intact. Two renewal steps
multiply the old lower bound by the square of the activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

variable (m p s n)

def defect (i a : ℕ) :=
  row m p s n (i+1) a^2-row m p s n i a*row m p s n (i+2) a

def endpoint (a : ℕ) :=
  m.boundary*row m p s n 1 a-m.z*row m p s n 0 (a+p)

variable (hr : RegularPairs p m.z)
include hr

theorem defect_zero (a : ℕ) :
    row m p s n 0 a * endpoint m p s n a ≤ defect m p s n 0 a := by
  have h := spread_left m p s n hr (by omega : 0 ≤ s+1) a
  rw [defect,endpoint,advance]
  linarith only [h,congrArg (row m p s n 1 a * ·) (start m p s n a)]

theorem defect_one (a : ℕ) :
    -m.z*row m p s n 0 (a+p)*endpoint m p s n a ≤ defect m p s n 1 a := by
  have h := spread_left m p s n hr (by omega : 1 ≤ s+1) a
  have g := spread_right m p s n hr (by omega : 0 ≤ s+1) a
  have r := minor hr (n:=n) (by omega : 0 ≤ s+1) (by omega : a ≤ a+p)
  rw [defect,endpoint,advance m p s n 1,advance m p s n 0]
  rw [advance m p s n 0] at h
  have ht := congrArg (fun x => m.z*row m p s n 1 (a+p)*x) (start m p s n a)
  linarith only [h,mul_le_mul_of_nonneg_left g m.hz,
    mul_le_mul_of_nonneg_left r (mul_nonneg m.hz m.hb),ht]

theorem defect_step (i a : ℕ) (hi : i+2 ≤ s+1) :
    m.z^2*defect m p s n i (a+p) ≤ defect m p s n (i+2) a := by
  have h := spread_left m p s n hr hi a
  have g := spread_right m p s n hr (by omega : i+1 ≤ s+1) a
  unfold defect
  rw [advance m p s n (i+2) a,advance m p s n (i+1) a,advance m p s n i a]
  rw [advance m p s n (i+1) a,advance m p s n i a] at h
  linarith only [h,mul_le_mul_of_nonneg_left g m.hz]

end Fibre

end Patterns.Weighted.AxisFlow
