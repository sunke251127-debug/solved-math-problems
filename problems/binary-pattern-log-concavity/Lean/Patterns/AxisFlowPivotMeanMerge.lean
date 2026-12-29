import Patterns.AxisFlowPivotMeanPair

/-!
# Merging the boundary terms at a common hit total

All four choices of the two boundary flags have the same signed
weight. Bilinearity carries the estimate to the original center.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

variable {S S' T T' : ScoreSlice}

theorem ScoreSlice.Balanced.left (h : S.Balanced k i j L T) (h' : S'.Balanced k i j L T)
    (hx : 0 ≤ x) : (ScoreSlice.merge x S S').Balanced k i j L T := by
  unfold Balanced excess at h h' ⊢
  simp only [ScoreSlice.merge]
  linarith only [h,mul_le_mul_of_nonneg_left h' hx]

theorem ScoreSlice.Balanced.right (h : S.Balanced k i j L T) (h' : S.Balanced k i j L T')
    (hx : 0 ≤ x) : S.Balanced k i j L (ScoreSlice.merge x T T') := by
  unfold Balanced excess at h h' ⊢
  simp only [ScoreSlice.merge]
  linarith only [h,mul_le_mul_of_nonneg_left h' hx]

theorem FiveForward.center (H : FiveForward) (hp : c.p=5) (hk : 4 ≤ c.k) (hi : j ≤ i) :
    (raisedCenter c i).Balanced c.k i j (fiveMean c (i+j)) (raisedCenter c j) := by
  rw [raised_split (by omega : 2 ≤ c.k),raised_split (by omega : 2 ≤ c.k)]
  have hh (a b : ℕ) := H.cut hp hk hi (e:=a) (h:=b)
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

end Patterns.Weighted.AxisFlow
