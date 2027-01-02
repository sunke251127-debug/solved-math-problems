import Patterns.AxisFlowSlopeTransfer

/-!
# Targets for the Gaussian coordinates

The curvature in the rate includes the mixed product
of the two first derivatives. The orientation enters
the skew of the move with the opposite sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

def countTarget (g : ℝ) := g^2/2
def rateTarget (g u d : ℝ) := 3/2*g^2*d-g*u
def moveTarget (o g : ℝ) := -o*g

theorem slope_limits (hg : 0 ≤ x) (hg' : x ≤ 251/250) (hu : 0 ≤ u) (hu' : u ≤ 3/25)
    (hd : |d| ≤ 1/8) (ho : |o| = 1) :
    AbsBound (countTarget x) (13/25) ∧ AbsBound (rateTarget x u d) (1/3) ∧
      AbsBound (moveTarget o x) (101/100) := by
  have hx : AbsBound x (251/250) := (abs_of_nonneg hg).trans_le hg'
  have hq : AbsBound u (3/25) := (abs_of_nonneg hu).trans_le hu'
  have ht : AbsBound d (1/8) := hd
  have hs : AbsBound (-o) 1 := by rw [AbsBound,abs_neg,ho]
  refine ⟨?_,?_,(hs.mul hx).relax (by norm_num)⟩
  · rw [countTarget,AbsBound,abs_of_nonneg (by positivity)]
    linarith only [pow_le_pow_left₀ hg hg' 2]
  have hr : AbsBound (3/2) (3/2) := by norm_num [AbsBound]
  exact ((((hr.mul hx.sq).mul ht).sub (hx.mul hq))).relax (by norm_num)

theorem slope_target_eq (o : ArcSide) (g u d v : ℝ) :
    slopeTarget (countTarget g) d (rateTarget g u d) (moveTarget o.orient g) (o.orient*v) =
      2*(g*u-g^2*d)-o.orient*v*g^2 := by
  cases o <;> unfold slopeTarget countTarget rateTarget moveTarget <;>
    simp only [ArcSide.orient] <;> ring

end Patterns.Weighted.AxisFlow
