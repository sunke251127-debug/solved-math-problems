import Patterns.AxisFlowPivotMeanRay

/-!
# A sufficient test restricted to the shorter residual lengths

The scaled upper bound never exceeds the original one. The long
range therefore follows directly from the reverse comparison.
The only remaining scalar test concerns shorter lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def FiveShort : Prop :=
  ∀ k s q i j t : ℕ, ∀ L : ℝ,
    4 ≤ k → k ≤ s → s ≤ k+1 → 1 ≤ q → k ≤ q+2*i+1 → q+2*i ≤ k+1 → j < i →
    2*(t:ℝ)+3*(i-j:ℕ) ≤ 2*L → 2*L ≤ 2*(t:ℝ)+3*(i-j:ℕ)+2 → 2*t+1 < 5*q →
    let Y := fiveScaled s q t (i-j)
    1 ≤ Y → (1+fiveFee L)*(Y-1)^2 ≤ fiveLimit k s q (q+i) t i j L*Y

theorem FiveShort.forward (H : FiveShort) : FiveForward := by
  intro k s q i j t L hk hs hu hq hr hr' hj hl hv
  dsimp only
  intro hy
  rcases lt_or_ge (2*t+1) (5*q) with ht|ht
  · exact H k s q i j t L hk hs hu hq hr hr' hj hl hv ht hy
  have hx : 0 ≤ L := by
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) (i-j)]
  have he := five_scaled_le s q t (i-j)
  exact FiveMoment.ratio_transfer hy he (by unfold fiveFee; positivity)
    (FiveMoment.long_test hk hs hu hq hr hr' hj hx ht (hy.trans he))

theorem FiveShort.ray (H : FiveShort) : valid 2 1 = Set.Ici 0 :=
  H.forward.ray

end Patterns.Weighted.AxisFlow
