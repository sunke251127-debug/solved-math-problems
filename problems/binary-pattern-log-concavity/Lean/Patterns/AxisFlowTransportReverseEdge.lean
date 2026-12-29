import Patterns.AxisFlowTransportReverseValue

/-!
# The reverse support edge from score four onward

The reverse edge uses only the linear part of the allowance.
Its required rate is 12/(p(p−1)). The common forward-edge rate
is sufficient for both edge comparisons.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.reverse_edge (F : PairFrame p k s r w i j)
    (ha : 12 ≤ A*((p:ℝ)*(p-1:ℝ)))
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (hi : 2*i = r+1) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hs,ht⟩ := F.raw a n
  have hm : (rawSlice p s n r i a).mid=0 := by
    apply le_antisymm _ hs.center
    apply le_of_not_gt
    intro hx
    have := ((raw_mid F.ranges.1).mp hx).1
    omega
  have hu : (rawSlice p s n r i a).lo=0 := by
    obtain ⟨hp,hs0,hr,_,_⟩ := F.ranges
    apply le_antisymm _ hs.lower
    apply le_of_not_gt
    intro hx
    have := ((raw_lower hp hs0 hr).mp hx).1
    omega
  rw [ScoreSlice.Pays,ScoreSlice.excess,hm,hu]
  linarith only [mul_le_mul_of_nonneg_left (F.reverse_value ha hl hi)
    (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem EdgeRate.reverse (he : EdgeRate p A) (hp : 4 ≤ p) (ha : 0 ≤ A) :
    12 ≤ A*((p:ℝ)*(p-1:ℝ)) := by
  have hh : (4:ℝ) ≤ p := by exact_mod_cast hp
  rcases he with he|he
  · have hl : 12 ≤ (p:ℝ)*(p-1) := by nlinarith
    exact hl.trans (le_mul_of_one_le_left (by linarith) he)
  linarith only [he,mul_nonneg ha (show 0 ≤ (p:ℝ)-1 by linarith)]

end Patterns.Weighted.AxisFlow
