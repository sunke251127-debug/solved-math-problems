import Patterns.AxisFlowBiProduct

/-!
# Embedding the two ordinary coefficient rows

The two embeddings turn convolution into product and evaluation of
a separated product into ordinary multiplication of counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def along (f : Coeffs) : Series := PowerSeries.mk fun n => PowerSeries.C (f n)

def up (g : Coeffs) : Series := PowerSeries.C (PowerSeries.mk g)

theorem along_conv (f g : Coeffs) : along (f ⊛ g) = along f*along g := by
  apply PowerSeries.ext
  intro n
  simp only [along,coeff_product,PowerSeries.coeff_mk,convolve,map_sum,map_mul]

theorem up_conv (f g : Coeffs) : up (f ⊛ g) = up f*up g := by
  rw [up,up,up,← map_mul]
  apply congrArg PowerSeries.C
  apply PowerSeries.ext
  intro n
  simp only [coeff_product,PowerSeries.coeff_mk,convolve]

theorem entry_axes (f g : Coeffs) (i j : ℕ) :
    entry (along f*up g) i j = f i*g j := by
  rw [entry,along,up,PowerSeries.coeff_mul_C,PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]

theorem along_add (f g : Coeffs) : along (f+g) = along f+along g := by
  apply PowerSeries.ext
  intro n
  simp only [along,PowerSeries.coeff_mk,Pi.add_apply,map_add]

theorem up_add (f g : Coeffs) : up (f+g) = up f+up g := by
  rw [up,up,up,← map_add]
  apply congrArg PowerSeries.C
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mk,Pi.add_apply,map_add]

end Bi

end Patterns.Weighted.AxisFlow
