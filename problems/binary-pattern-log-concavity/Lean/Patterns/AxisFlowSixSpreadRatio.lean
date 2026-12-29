import Patterns.AxisFlowSixSpreadShort

/-!
# A common ratio when the forward loss is small

The placement estimate leaves enough to include the factor 25/24 from the product argument.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem ratio_bound (F : PairFrame 6 k s r w i j) (hr : 2*i ≤ r) (t : ℕ) (L : ℝ) :
    let Y := fiveRatio (r-2*i) (i-j)
    25/24*(Y-1)^2 ≤ limit k s (r-2*i) (r-i) t i j L*Y := by
  have hi := F.lt
  have hu := F.left_le
  have hb := ReverseBound.budget (by decide : 6 ≤ 6) (F.score.trans F.free) F.free_le
    (by omega : j ≤ k+1) (ReverseBound.price F hr rfl rfl rfl) t
  have hc : 25/24*fiveCost (r-2*i) (i-j) ≤ base k s (r-2*i) (r-i) t j := by
    change 25/24*ReverseBound.cost (r-2*i) (i-j) ≤ _
    rw [ScoreBudget,zero_mul,zero_mul,add_zero] at hb
    rw [base,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
    linarith only [hb]
  dsimp only
  rw [five_ratio_cost,limit,Nat.cast_sub hi.le]
  have hh := hc.trans (le_add_of_nonneg_right
    (div_nonneg (credit_nn k L) (show 0 ≤ (i:ℝ)+j by positivity)))
  have hy : 0 ≤ fiveRatio (r-2*i) (i-j) := by unfold fiveRatio; positivity
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg ((i:ℝ)-j)) hy)]

theorem reverse_cross (F : PairFrame 6 k s r w i j) (hr : 2*i ≤ r)
    (ht : n=sliceStart 6 s r i a+(t+2)) (hv : n=sliceStart 6 s w j a+v) :
    let S := raisedRaw 6 s n r i a
    let T := raisedRaw 6 s n w j a
    S.hi*T.lo ≤ fiveRatio (r-2*i) (i-j)*(S.mid*T.mid) := by
  obtain ⟨hS,hT⟩ := F.raised a n
  have hu := F.near'
  have hj := F.lt
  apply (ReverseBound.product F (by decide) hr ht hv).trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hS.center hT.center)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show shiftTop (r-2*i) (w-2*j) ≤ r-2*i+1+2*(i-j) by unfold shiftTop; omega)

end SixSpread

end Patterns.Weighted.AxisFlow
