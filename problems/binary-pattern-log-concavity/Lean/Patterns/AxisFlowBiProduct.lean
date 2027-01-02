import Patterns.AxisFlowBiBasic

/-!
# Coefficient extraction for a product

Products are finite rectangular sums at every bidegree. A coefficient
with either argument below the shift is assigned zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem coeff_product {R : Type*} [CommSemiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f*g) =
      ∑ i ∈ range (n+1), PowerSeries.coeff i f*PowerSeries.coeff (n-i) g := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem entry_mul (F G : Series) (i j : ℕ) :
    entry (F*G) i j = ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
      entry F a b * entry G (i-a) (j-b) := by
  unfold entry
  rw [coeff_product,map_sum]
  exact sum_congr rfl fun _ _ => coeff_product _ _ _

theorem entry_x (F : Series) (a i j : ℕ) :
    entry (xx^a*F) i j = if a ≤ i then entry F (i-a) j else 0 := by
  rw [entry,xx,PowerSeries.coeff_X_pow_mul']
  split <;> simp only [entry,map_zero]

theorem entry_y (F : Series) (b i j : ℕ) :
    entry (yy^b*F) i j = if b ≤ j then entry F i (j-b) else 0 := by
  rw [entry,yy,← map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul'] <;> rfl

theorem entry_one (i j : ℕ) : entry 1 i j = if i=0 ∧ j=0 then 1 else 0 := by
  rw [entry,PowerSeries.coeff_one]
  split <;> simp_all [PowerSeries.coeff_one]

theorem entry_monomial (a b i j : ℕ) :
    entry (xx^a*yy^b) i j = if i=a ∧ j=b then 1 else 0 := by
  conv_lhs => rw [entry_x,← mul_one (yy^b)]
  simp only [entry_y,entry_one]
  split_ifs <;> first | rfl | omega

end Bi

end Patterns.Weighted.AxisFlow
