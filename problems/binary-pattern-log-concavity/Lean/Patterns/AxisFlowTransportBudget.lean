import Patterns.AxisFlowTransportForwardRatio

/-!
# The scalar inequality for the preceding hit

Clear the two neighboring slot factors and the central count.
The same scalar criterion works in both directions of a comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def ScoreBudget (p k s q m t : ℕ) (A B x : ℝ) : Prop :=
  ((q:ℝ)+1)*(q+2)*((k:ℝ)+1)^2*x ≤
    A*((k:ℝ)+1)*(m+1)*prevRate p s q t+B*((q:ℝ)+1)*(q+2)

theorem budget_allows (hp : 2 ≤ p) (hi : 1 ≤ i) (hr : 2*i ≤ r)
    (ht : n=sliceStart p s r i a+t)
    (he : ScoreBudget p k s (r-2*i) (r-i) t A B x) :
    ScoreSlice.allowance k i A B x (rawSlice p s n r i a) := by
  have hh := raw_prev_rate hp hi hr ht
  have hm := (raw_mid (s:=s) (n:=n) (r:=r) (i:=i) (a:=a) hp).mpr ⟨hr,show sliceStart p s r i a ≤ n by omega⟩
  unfold ScoreBudget at he
  unfold ScoreSlice.allowance
  apply le_of_mul_le_mul_left _ (show 0 < (((r-2*i:ℕ):ℝ)+1)*(((r-2*i:ℕ):ℝ)+2) by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hm.le),
    congrArg (fun u : ℝ => A*((k:ℝ)+1)*u) hh]

theorem PairFrame.forward_budget (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t)
    (he : ScoreBudget p k s (r-2*i) (r-i) t A B (forwardCost p t)) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hp,_,_,_,hi⟩ := F.ranges
  have hr := (F.forward_range hl).1
  exact ScoreSlice.of_excess (F.raw a n).2 (F.forward_excess hl ht)
    (budget_allows hp hi (by omega) ht he)

end Patterns.Weighted.AxisFlow
