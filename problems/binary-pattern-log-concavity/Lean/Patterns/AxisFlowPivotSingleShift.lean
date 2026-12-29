import Patterns.AxisFlowPivotSingleSpare

/-!
# A reverse ratio independent of the total score

The width-five delay gives a ratio controlled just by the remaining
slots and the distance in hit count. Both shifts of the pivot are allowed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveRatio (q d : ℕ) : ℝ := ((q:ℝ)+1+2*d)/(q+1:ℝ)

def fiveCost (q d : ℕ) : ℝ := 4/(((q:ℝ)+1)*(q+1+2*d))

theorem five_ratio_cost (q d : ℕ) :
    (fiveRatio q d-1)^2 = (d:ℝ)^2*fiveCost q d*fiveRatio q d := by
  unfold fiveRatio fiveCost
  field_simp
  ring

theorem PairFrame.five_shift (F : PairFrame 5 k s r w i j) (hr : 2*i ≤ r)
    (ht : n=sliceStart 5 s r i a+(t+2)) (hv : n=sliceStart 5 s w j a+v) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    S.hi*T.lo ≤ fiveRatio (r-2*i) (i-j)*(S.mid*T.mid) := by
  have hp : 1 ≤ 5 := by decide
  have hk := F.score
  have hs := F.free
  have hj := F.lt
  have hw := F.near
  have hw' := F.near'
  have hu : 2*j+1 ≤ w := by omega
  have hn : 0 < ((w-j:ℕ):ℝ) := by exact_mod_cast (show 0 < w-j by omega)
  have hx : 0 < ((r-2*i:ℕ):ℝ)+1 := by positivity
  obtain ⟨hS,hT⟩ := F.raised a n
  refine product_factor (mul_pos hx (score_rate_pos hp s (r-2*i) t)) hn hS.center hT.center
    (raw_hi_rate (by decide) hr ht) (raised_lo_rate (by decide) (by omega) hu hv) ?_
  have hh : w-2*j ≤ s+1 := by have := F.right_le; omega
  have hm : w-j ≤ k+1 := by have := F.right_le; omega
  have hq : w-2*j ≤ r-2*i+1+2*(i-j) := by omega
  refine five_cross hx (by positivity) hn.le ?_ (by positivity) ?_ (by positivity)
    ?_ ?_ (by positivity) (five_spare_rate hk hs (F.reverse_slots ht hv) hh)
    (score_rate_pos hp _ _ _).le
  · exact_mod_cast hm
  · exact_mod_cast hq
  · apply (F.shift_scale hr).trans
    apply mul_le_mul_of_nonneg_left _ hn.le
    exact_mod_cast (show shiftTop (r-2*i) (w-2*j) ≤ r-2*i+1+2*(i-j) by
      unfold shiftTop; omega)
  rcases F.five_spare hr with h|h
  · left
    exact_mod_cast h
  right
  exact_mod_cast h

end Patterns.Weighted.AxisFlow
