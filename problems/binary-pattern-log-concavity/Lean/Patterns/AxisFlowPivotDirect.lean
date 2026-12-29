import Patterns.AxisFlowPivotBudget
import Patterns.AxisFlowTransportDirectTransfer

/-!
# Use the scaled rate in the direct comparison

Compare the raised lower entry against the other upper entry.
Raising the order on the left already covers the score multiplier,
so the two score rates can be compared at the same free order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_lift_rate (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s) (t : ℕ) :
    scoreLift s*scoreRate p (s-1) q t ≤ scoreRate p s q t := by
  rw [scoreLift,div_mul_eq_mul_div,div_le_iff₀
    (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega)),mul_comm _ (s:ℝ)]
  exact score_rate_raise hp hs hq t

theorem PairFrame.raised_transfer (F : PairFrame p k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+(v+2))
    (hh : scoreRate p s (r-2*i-1) t ≤ y*scoreRate p s (w-2*j) v) :
    (raisedRaw p s n r i a).lo*(raisedRaw p s n w j a).hi ≤
      y*((raisedRaw p s n r i a).mid*(raisedRaw p s n w j a).mid) := by
  obtain ⟨hp,hs,_⟩ := F.ranges
  have hw := F.left_le
  have hk := F.free
  have hl := score_lift_pos hs
  have hx : scoreRate p (s-1) (r-2*i-1) t ≤
      y/scoreLift s*scoreRate p s (w-2*j) v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm _ (scoreLift s)]
    exact (score_lift_rate (by omega) hs (by omega) t).trans hh
  have he := F.direct_transfer hr ht hv hx
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm _ (scoreLift s)] at he
  simp only [raisedRaw,ScoreSlice.raised,mul_assoc]
  simpa only [mul_assoc] using he

theorem PairFrame.raised_middle (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    0 < (raisedRaw p s n r i a).mid*(raisedRaw p s n w j a).mid := by
  have hp := F.ranges.1
  obtain ⟨hr,_,_,hn⟩ := F.raised_forward_range hl
  have hj := F.lt
  have hw := F.near
  apply mul_pos <;> rw [raised_mid hp] <;> omega

end Patterns.Weighted.AxisFlow
