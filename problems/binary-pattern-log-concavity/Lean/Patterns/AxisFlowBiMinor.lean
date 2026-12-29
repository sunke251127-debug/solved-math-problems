import Patterns.AxisFlowBiAxes

/-!
# The length minor as an antisymmetric series

The coefficient at the two lengths is the determinant with those
lengths as rows. The sign convention places the earlier row first.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem along_scale (x : ℝ) (f : Coeffs) : along (x • f) = scalar x*along f := by
  apply PowerSeries.ext
  intro n
  simp only [along,scalar,RingHom.comp_apply,PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul,Pi.smul_apply,smul_eq_mul,map_mul]

theorem up_scale (x : ℝ) (f : Coeffs) : up (x • f) = scalar x*up f := by
  rw [up,scalar,RingHom.comp_apply,up,← map_mul]
  apply congrArg PowerSeries.C
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,Pi.smul_apply,smul_eq_mul]

def minor (f g : Coeffs) : Series := along f*up g-along g*up f

def diagonal (f : Coeffs) : Series := along f*up f

theorem entry_minor (f g : Coeffs) (i j : ℕ) :
    entry (minor f g) i j = f i*g j-f j*g i := by
  rw [minor,entry_sub,entry_axes,entry_axes,mul_comm (g i)]

theorem entry_diagonal (f : Coeffs) (i j : ℕ) :
    entry (diagonal f) i j = f i*f j := entry_axes f f i j

theorem minor_common (f g u : Coeffs) :
    minor (u ⊛ f) (u ⊛ g) = minor f g*diagonal u := by
  simp only [minor,diagonal,along_conv,up_conv]
  ring

theorem diagonal_conv (f g : Coeffs) :
    diagonal (f ⊛ g) = diagonal f*diagonal g := by
  simp only [diagonal,along_conv,up_conv]
  ring

end Bi

end Patterns.Weighted.AxisFlow
