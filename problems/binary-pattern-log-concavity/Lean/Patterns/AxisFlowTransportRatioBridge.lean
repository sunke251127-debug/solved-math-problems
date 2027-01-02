import Patterns.AxisFlowTransportNineFirst

/-!
# A ratio bound with both endpoint factors

Keep the unused fraction at the end of the increment as well
as at its beginning. This form composes without further loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.ratio_bridge (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+1)-pileRatio f (s+2) t) ≤
      (1-pileRatio f (s+2) t)*(1-pileRatio f (s+2) (t+1)) := by
  let u := pileRatio f (s+2) t
  let v := pileRatio f (s+2) (t+1)
  have he := h.peel s (t+1)
  have hn : v < 1 := h.ratio_lt _ _
  have hw : (1-u)*((s:ℝ)+1+v) ≤ ((s:ℝ)+2)*(1-v) := by
    apply le_of_mul_le_mul_right _ (show 0 < v from h.ratio_next_pos _ _)
    have hh : (1-u)*v = pileRatio f (s+1) (t+1)*(1-v) := h.ratio_step (s+1) t
    change ((s:ℝ)+1+v)*pileRatio f (s+1) (t+1) ≤ ((s:ℝ)+2)*v at he
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hn.le),
      congrArg (fun w => ((s:ℝ)+1+v)*w) hh]
  change ((s:ℝ)+2)*(v-u) ≤ (1-u)*(1-v)
  linarith only [hw]

theorem HitBase.ratio_span (h : HitBase f) (s t d : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+d)-pileRatio f (s+2) t) ≤
      (d:ℝ)*(1-pileRatio f (s+2) t)*(1-pileRatio f (s+2) (t+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := sub_nonneg.mpr (h.ratio_lt (s+1) t).le
    have h₂ := sub_pos.mpr (h.ratio_lt (s+1) (t+d))
    have h₃ := sub_nonneg.mpr (h.ratio_lt (s+1) (t+d+1)).le
    rw [← Nat.add_assoc,Nat.cast_succ]
    apply le_of_mul_le_mul_right _ h₂
    linarith! only [mul_le_mul_of_nonneg_right ih h₃,
      mul_le_mul_of_nonneg_left (h.ratio_bridge s (t+d)) h₁]

end Patterns.Weighted.AxisFlow
