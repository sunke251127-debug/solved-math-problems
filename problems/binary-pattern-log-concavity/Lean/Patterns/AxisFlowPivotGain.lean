import Patterns.AxisFlowPivotBlock

/-!
# A retained slot in the two level factors

For the scaled comparison the number of free slots is
larger by one. Each level can therefore retain four over p
times its original share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem gain (hp : 7 ≤ p) (hs : 2 ≤ s) (hq : q+3 ≤ s)
    (t : ℕ) :
    windowLevel p s q t+4/(p:ℝ)*windowShare p s (q-1) t ≤
      windowLevel p s (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hc : (2-4/(p:ℝ))*((q:ℝ)+2) ≤ (2-4/(p:ℝ))*((s:ℝ)-1) := by
    apply mul_le_mul_of_nonneg_left _ (loss_pos hp).le
    linarith only [show (q:ℝ)+3 ≤ s by exact_mod_cast hq]
  have he := delay hp (by omega : 1 ≤ s-1)
    (by omega : q-1 ≤ q+2-1) t
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s),Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,
    show q+2-1=q+1 by omega] at he
  apply le_of_mul_le_mul_left _
    (show 0 < (s:ℝ)-1 by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < s)))
  rw [windowLevel,windowLevel,Nat.cast_add]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (q:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_right hc (window_share_nn hp' (by omega : 1 ≤ s) (q-1) t)]

theorem growth (hp : 7 ≤ p) (hs : 4 ≤ s) (hq : q+3 ≤ s) (t : ℕ) :
    windowLevel p s q (t+1)*(windowLevel p (s+1) q t+
      5/(p:ℝ)*windowShare p (s+1) (q-1) t) ≤
    windowLevel p s (q+2) (t+(p-2)+1)*windowLevel p (s+1) (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hs' : 1 ≤ s := by omega
  have hv : 1 ≤ s+1 := by omega
  have hg : 0 ≤ 4/(p:ℝ) := by positivity
  have h₁ := window_share_nn hp' hs' (q-1) (t+1)
  have h₂ := window_share_nn hp' hv (q-1) t
  have ha := mul_le_mul (gain hp (by omega) hq (t+1))
    (gain hp (by omega : 2 ≤ s+1) (by omega : q+3 ≤ s+1) t)
    (add_nonneg (window_level_nn hp' hv _ _) (mul_nonneg hg h₂))
    (window_level_nn hp' hs' _ _)
  rw [show t+1+(p-2)=t+(p-2)+1 by omega] at ha
  rw [show 5/(p:ℝ)=4/(p:ℝ)+(4/(p:ℝ))/4 by ring]
  linarith only [ha,mul_le_mul_of_nonneg_left
      (window_mixed hp' (by omega) (by omega : q+2 ≤ s) t) hg,
    mul_nonneg (mul_nonneg hg h₁) (mul_nonneg hg h₂)]

end WindowSlope

end Patterns.Weighted.AxisFlow
