import Patterns.AxisFlowPivotFiveRepeat

/-!
# A shorter upper bound for the forward product

In the short range the quantitative step improves the old bound.
Reserve the last step so that the range is linear in the shifted
indices. The original bound also holds outside this range and can be
used in either case when it suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveScaled (s q t d : ℕ) : ℝ :=
  if 2*(t+3*(d-1)) ≤ s then fiveAhead s q t d*(5*(s:ℝ)/(5*s+7*(d-1:ℕ)))
  else fiveAhead s q t d

theorem five_scaled_le (s q t d : ℕ) :
    fiveScaled s q t d ≤ fiveAhead s q t d := by
  unfold fiveScaled
  split
  · have hh : 0 ≤ fiveAhead s q t d := by
      unfold fiveAhead fiveLead fivePace
      positivity
    apply mul_le_of_le_one_right hh
    by_cases he : s=0
    · simp [he]
    have hs : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right (by positivity)
  exact le_rfl

theorem PairFrame.five_scaled (F : PairFrame 5 k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+(v+2)) :
    (raisedRaw 5 s n r i a).lo*(raisedRaw 5 s n w j a).hi ≤
      fiveScaled s (r-2*i) t (i-j)*
        ((raisedRaw 5 s n r i a).mid*(raisedRaw 5 s n w j a).mid) := by
  unfold fiveScaled
  split
  · rename_i hl
    have hj := F.lt
    have hk := F.free
    have hb := F.left_le
    have hw := F.near
    have hq : r-2*i-1+2*(i-j) ≤ s := by omega
    have hu : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
    have hx : v+1 ≤ t+3*(i-j) := by unfold sliceStart at ht hv; omega
    rw [fiveAhead,mul_assoc _ (fiveLead _ _ _)]
    exact F.placed_transfer hr ht hv (FiveMoment.early_lead (F.score.trans hk) hq hu hx (Nat.sub_le _ 1) hl)
  exact F.five_ahead hr ht hv

end Patterns.Weighted.AxisFlow
