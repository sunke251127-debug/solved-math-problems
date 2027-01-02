import Patterns.AxisFlowSixSpreadPair

/-!
# Combining the boundary cuts

Bilinearity preserves the signed correction because the weight depends only on the total.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

variable {S S' T T' : ScoreSlice}

theorem Balanced.left (h : Balanced k i j L S T) (h' : Balanced k i j L S' T)
    (hx : 0 ≤ x) : Balanced k i j L (ScoreSlice.merge x S S') T := by
  unfold Balanced ScoreSlice.excess at h h' ⊢
  simp only [ScoreSlice.merge]
  linarith only [h,mul_le_mul_of_nonneg_left h' hx]

theorem Balanced.right (h : Balanced k i j L S T) (h' : Balanced k i j L S T')
    (hx : 0 ≤ x) : Balanced k i j L S (ScoreSlice.merge x T T') := by
  unfold Balanced ScoreSlice.excess at h h' ⊢
  simp only [ScoreSlice.merge]
  linarith only [h,mul_le_mul_of_nonneg_left h' hx]

theorem center (hp : c.p=6) (hk : 4 ≤ c.k) (hi : j ≤ i) :
    Balanced c.k i j (mean c (i+j)) (raisedCenter c i) (raisedCenter c j) := by
  rw [raised_split (by omega : 2 ≤ c.k),raised_split (by omega : 2 ≤ c.k)]
  have hh (a b : ℕ) := cut hp hk hi (e:=a) (h:=b)
  have h₀ := hh 0 0 (Nat.zero_le _) (Nat.zero_le _)
  by_cases hb : boundary c=0
  · rw [hb,Nat.cast_zero]
    simpa only [ScoreSlice.merge,zero_mul,add_zero] using h₀
  have h₁ : 1 ≤ boundary c := by omega
  have h₀₁ := hh 0 1 (Nat.zero_le _) h₁
  have h₁₀ := hh 1 0 h₁ (Nat.zero_le _)
  have h₁₁ := hh 1 1 h₁ h₁
  exact (h₀.right h₀₁ (Nat.cast_nonneg _)).left (h₁₀.right h₁₁ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end SixSpread

end Patterns.Weighted.AxisFlow
