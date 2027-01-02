import Patterns.AxisFlowTipOdds

/-!
# Comparison constants for an even boundary row

The extremal scalar estimate at width five has equality for
k=4. The strict bound in the weight covers this endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

theorem even_price (hp : p=4 ∨ p=5) (hk : 4 ≤ k) (hr : k ≤ 2*i+2) :
    price k (costAt p k true) ≤ 2*(p:ℝ)*((i:ℝ)+1)^2 := by
  have h : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : (k:ℝ) ≤ 2*i+2 := by exact_mod_cast hr
  have hh : (k:ℝ)^2 ≤ 4*((i:ℝ)+1)^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k)
      (show (k:ℝ) ≤ 2*((i:ℝ)+1) by linarith) 2]
  have he : (true.toNat:ℕ)=1 := rfl
  rcases hp with rfl|rfl
  · have hf : (costAt 4 k true:ℝ) ≤ 2*(k:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show costAt 4 k true+1 ≤ 2*k by unfold costAt; omega)
    apply price_le (by unfold costAt; omega) hf (by positivity)
    norm_num
    have hg : (4:ℝ)^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h 2
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+9 by positivity),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) k),h]
  · apply price_le (by unfold costAt; omega) (U:=2*(k:ℝ))
      (by exact_mod_cast (show costAt 5 k true ≤ 2*k by unfold costAt; omega)) (by positivity)
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+5 by positivity),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (k:ℝ)*(5*k+9) by positivity)]

end Third

end Patterns.Weighted.AxisFlow
