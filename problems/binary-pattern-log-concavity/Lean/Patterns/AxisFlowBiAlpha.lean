import Patterns.AxisFlowBiTiles

/-!
# The ordinary and unrestricted differences

Use the two geometric inverses to give both differences a common
denominator. The unrestricted one explains the signed short factor
in the numerator of the first marked kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def alpha : Series := difference (step 4)

def alphaNum : Series := (1-xx)*yy^2*gatePoly yy-(1-yy)*xx^2*gatePoly xx

def minusPair : Series := delta 2-2*joint*delta 1

theorem alpha_form : alpha=alphaNum*geometric := by
  rw [alpha,difference,step_x,step_y,alphaNum,geometric_lines]
  symm
  calc
    _ = yy^2*gatePoly yy*lineY*((1-xx)*lineX)-
        xx^2*gatePoly xx*lineX*((1-yy)*lineY) := by ring
    _ = _ := by rw [line_x_inv,line_y_inv,mul_one,mul_one]

theorem minus_form : difference (unitPart ⊛ unitPart)=minusPair*geometric^2 := by
  rw [difference,free_x,free_y,minusPair,geometric_lines,delta,delta,joint]
  symm
  calc
    _ = yy^2*lineY^2*((1-xx)*lineX)^2-xx^2*lineX^2*((1-yy)*lineY)^2 := by ring
    _ = _ := by rw [line_x_inv,line_y_inv,one_pow,mul_one,mul_one]

theorem run_minus : Run (minusPair*geometric^2) := by
  rw [← minus_form]
  exact strong_free.weak

theorem strong_alpha : StrongRun alpha := strong_step 4

end Bi

end Patterns.Weighted.AxisFlow
