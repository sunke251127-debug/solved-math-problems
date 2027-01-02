import Patterns.AxisFlowTileOrder

/-!
# A determinant comparison with two different length kernels

Expand both products at the same length and pair the two
possible orders of the shifts. No division by a coefficient
or support assumption is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {A D F G : Coeffs}

theorem crossed (hk : Precedes A D) (hf : Precedes F G) (n : ℕ) :
    (A ⊛ F) n * (D ⊛ G) n ≤ (A ⊛ G) n * (D ⊛ F) n := by
  let U (a b : ℕ) :=
    A a*G (n-a)*(D b*F (n-b))-A a*F (n-a)*(D b*G (n-b))
  have he (a b : ℕ) : 0 ≤ U a b + U b a := by
    have hh : U a b + U b a =
        (A a*D b-A b*D a)*(F (n-b)*G (n-a)-F (n-a)*G (n-b)) := by
      unfold U
      ring
    rw [hh]
    rcases le_total a b with ha|ha
    · exact mul_nonneg (sub_nonneg.mpr (hk a b ha)) (sub_nonneg.mpr (hf _ _ (by omega)))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hk b a ha))
      (sub_nonpos.mpr (hf _ _ (by omega)))
  have hs : 0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n+1), (U a b + U b a) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => he a b
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f:=fun a b => U b a)] at hs
  simp only [U,sum_sub_distrib,← mul_sum,← sum_mul] at hs
  unfold convolve
  linarith only [hs]

end Patterns.Weighted.AxisFlow
