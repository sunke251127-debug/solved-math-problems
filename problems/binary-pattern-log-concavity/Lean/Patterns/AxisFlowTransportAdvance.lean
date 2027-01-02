import Patterns.AxisFlowTransportInterior

/-!
# Removing free coordinates while advancing the length

Combine the one-coordinate estimate and the prefix identity at
the same evaluation point. Their common positive ratio cancels.
Iteration gives a linear estimate for any number of advances.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.advance_one (F : HitBase f) (s t : ℕ) :
    ((s:ℝ)+2)*(1-pileRatio f (s+1) (t+1)) ≥
      ((s:ℝ)+1)*(1-pileRatio f (s+2) t) := by
  have he := F.peel s (t+1)
  have hh := F.ratio_step (s+1) t
  apply le_of_mul_le_mul_left _ (F.ratio_next_pos (s+2) t)
  linarith only [he,congrArg (fun a : ℝ => ((s:ℝ)+1)*a) hh]

theorem HitBase.advance (F : HitBase f) (hs : 1 ≤ s) (d t : ℕ) :
    (s:ℝ)*(1-pileRatio f (s+d) t) ≤
      ((s:ℝ)+d)*(1-pileRatio f s (t+d)) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    have hh : ((s:ℝ)+d)*(1-pileRatio f (s+d+1) t) ≤
        ((s:ℝ)+d+1)*(1-pileRatio f (s+d) (t+1)) := by
      have hn := F.advance_one (s+d-1) t
      rw [show s+d-1+2=s+d+1 by omega,Nat.sub_add_cancel (by omega : 1 ≤ s+d),
        Nat.cast_sub (by omega : 1 ≤ s+d)] at hn
      push_cast at hn
      linarith only [hn]
    have he := ih (t+1)
    rw [show t+1+d=t+(d+1) by omega] at he
    rw [Nat.cast_succ,show s+d.succ = s+d+1 by omega]
    have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+d by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_left he (show 0 ≤ (s:ℝ)+d+1 by positivity)]

end Patterns.Weighted.AxisFlow
