import Patterns.AxisFlowArcMinor

/-!
# A slope bound without a noninteger length variable

For a positive correction use the previous length.
A negative correction and the next length give the
opposite inequality. Any geometric score scale works.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def ArcPanel.estimate (c : Center) (z : ℝ) :=
  ((c.k:ℝ)+1)*(arcLinear c.k (A.val c z) (A.response c z) -
    A.adjust*(arcRemainder c.k (A.val c z) (A.change c z)/A.amplify))

theorem ArcPanel.linear (h : Supported c z) :
    arcLinear c.k (A.val c z) (A.response c z) -
        A.adjust*arcLinear c.k (A.val c z) (A.change c z) =
      A.val c z (c.k-1)*A.val c z (c.k+1)*bend c z := by
  unfold arcLinear ArcPanel.response ArcPanel.change bend
  rw [A.center h.2.1,Nat.cast_sub c.hk,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  ring

theorem ArcPanel.exact_slope (hz : 0 < z) (h : Supported c z) :
    fall c.gap z =
      ((c.k:ℝ)+1)*(arcLinear c.k (A.val c z) (A.response c z) -
        A.adjust*arcLinear c.k (A.val c z) (A.change c z)) := by
  rw [fall_eq hz h,tilt,multiple_eq,A.linear h,A.product,mul_assoc]

theorem ArcPanel.lower {d : LocalAxis.Side} (h : Point P K d z c) (hz : 0 < z)
    (ha : 0 ≤ A.adjust) : A.estimate c z ≤ fall c.gap z := by
  rw [A.exact_slope hz h.rows,ArcPanel.estimate]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (A.minor h) ha) _) (by positivity)

theorem ArcPanel.upper {d : LocalAxis.Side} (h : Point P K d z c) (hz : 0 < z)
    (ha : A.adjust ≤ 0) : fall c.gap z ≤ A.estimate c z := by
  rw [A.exact_slope hz h.rows,ArcPanel.estimate]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonpos_left (A.minor h) ha) _) (by positivity)

end Patterns.Weighted.AxisFlow
