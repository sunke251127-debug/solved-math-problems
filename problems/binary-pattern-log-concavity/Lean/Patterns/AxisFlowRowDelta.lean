import Patterns.DimerExpansion
import Patterns.LengthParts

/-!
# A two-index inequality for factorial log-concavity

The two first moments below are shifted on opposite sides
of the minor. This makes the inequality additive under
convolution. All formulas apply even at zeros of a row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def wedge (F G : Coeffs) (i j : ℕ) := F i*G j-F j*G i

def lag (F : Coeffs) := point 1 ⊛ F

def margin (s : ℕ) (F U L M V : Coeffs) (i j : ℕ) :=
  2*(s:ℝ)*wedge F U i j-wedge F V i j-wedge L M i j

def test (s : ℕ) (F : Coeffs) :=
  margin s F (unitPart ⊛ F) (lag F) (moment F) (lag (moment F))

def Condition (s : ℕ) (F : Coeffs) : Prop :=
  ∀ i j, i ≤ j → 0 ≤ test s F i j

theorem swap_test (s : ℕ) (F : Coeffs) (i j : ℕ) : test s F j i = -test s F i j := by
  unfold test margin wedge
  ring

theorem lag_at (hF : F 0=0) (i : ℕ) : lag F i=F (i-1) := by
  rw [lag,point_shift _ hF,delay]

theorem test_form (s : ℕ) (hF : F 0=0) (i j : ℕ) :
    test s F i j =
      2*(s:ℝ)*(F i*(unitPart ⊛ F) j-F j*(unitPart ⊛ F) i)-
      ((j:ℝ)-i-1)*F i*F (j-1)-((j:ℝ)-i+1)*F (i-1)*F j := by
  have hm : moment F 0=0 := by simp [moment]
  unfold test margin wedge
  rw [lag_at hm,lag_at hm,lag_at hF,lag_at hF]
  cases i <;> cases j <;> simp [moment,hF] <;> ring

end RowNewton

end Patterns.Weighted.AxisFlow
