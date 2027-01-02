import Patterns.AxisFlowBiBoundary

/-!
# Two score steps for a length minor

Expand the higher row first. Substituting one more recurrence only
in the domino contribution leaves a minor two scores earlier with
a common stable multiplier.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {Z z w b : ℝ} {v : Model Z} {i j n p : ℕ} {A B F G S : Series}
  {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def scoreMinor (v : Model Z) (i : ℕ) : Series :=
  minor (tiles v 4 0 i) (tiles v 4 0 (i+1))

theorem minor_recur (f g : Coeffs) (z : ℝ) :
    minor g (step 4 ⊛ g+z • (domino 4 ⊛ f)) =
      alpha*diagonal g+scalar z*minor g (domino 4 ⊛ f) := by
  simp only [minor,alpha,difference,diagonal,along_add,up_add,along_scale,up_scale,
    along_conv,up_conv]
  ring

theorem minor_domino (f g : Coeffs) (z : ℝ) :
    minor (step 4 ⊛ g+z • (domino 4 ⊛ f)) (domino 4 ⊛ g) =
      beta*diagonal g+scalar z*diagonal (domino 4)*minor f g := by
  simp only [beta,minor,diagonal,along_add,up_add,along_scale,up_scale,along_conv,up_conv]
  ring

theorem score_step (v : Model Z) (i : ℕ) :
    scoreMinor v (i+2)=contribution v i+twice v.z*scoreMinor v i := by
  have h₁ : tiles v 4 0 (i+2)=step 4 ⊛ tiles v 4 0 (i+1)+
      v.z • (domino 4 ⊛ tiles v 4 0 i) := by rw [tiles]
  have h₂ : tiles v 4 0 (i+2+1)=step 4 ⊛ tiles v 4 0 (i+2)+
      v.z • (domino 4 ⊛ tiles v 4 0 (i+1)) := by rw [tiles]
  rw [scoreMinor,h₂,minor_recur,contribution,squareRow,squareRow,twice,scoreMinor]
  have ht : minor (tiles v 4 0 (i+2)) (domino 4 ⊛ tiles v 4 0 (i+1)) =
      beta*diagonal (tiles v 4 0 (i+1))+
        scalar v.z*diagonal (domino 4)*minor (tiles v 4 0 i) (tiles v 4 0 (i+1)) := by
    rw [h₁,minor_domino]
  rw [ht]
  ring

end Bi

end Patterns.Weighted.AxisFlow
