import Patterns.AxisFlowPivotTurnSlots

/-!
# Paying for the larger reverse factor

A multiplier of five fourths covers the full reverse cost at every
score. This is more than the largest possible fee of six fifths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_turn_cost (hs : 4 ≤ s) (hj : j ≤ k+1)
    (hd : 1 ≤ d) (hm : m=q+d+j) (hk : k ≤ q+2*(d+j)+1) (t : ℕ) :
    5/4*fiveCost q d ≤ fiveBase k s q m t j := by
  have hh := five_turn_slots hd hm hk
  have hx : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  have hy : 0 < (k:ℝ)+2-j := by linarith
  have hz : 20 ≤ prevRate 5 s q t := by
    have h := shift_previous (by decide : 5 ≤ 5) hs q t
    norm_num at h
    linarith
  have hl : 20 ≤ scoreLift s*prevRate 5 s q t := by
    linarith only [mul_le_mul (score_lift_le (by omega : 1 ≤ s)) hz
      (by norm_num) (score_lift_pos (by omega : 1 ≤ s)).le]
  have he := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((k:ℝ)+2)*((m:ℝ)+1)*(q+1+2*d) by positivity)
  rw [fiveCost,fiveBase,slotSlope]
  field_simp
  linarith only [he,hh]

theorem PairFrame.five_turn (F : PairFrame 5 k s r w i j)
    (hr : 2*i ≤ r) (hl : 0 ≤ L) (t : ℕ) :
    let Y := fiveRatio (r-2*i) (i-j)
    (1+fiveFee L)*(Y-1)^2 ≤ fiveLimit k s (r-2*i) (r-i) t i j L*Y := by
  have hd := F.lt
  have h₁ := F.left
  have h₂ := F.left_le
  have he := five_turn_cost (F.score.trans F.free) (by omega : j ≤ k+1)
    (by omega : 1 ≤ i-j) (by omega : r-i=r-2*i+(i-j)+j)
    (by omega : k ≤ r-2*i+2*((i-j)+j)+1) t
  have hh : 0 ≤ fiveCost (r-2*i) (i-j) := by unfold fiveCost; positivity
  have hb : 0 ≤ fiveCredit k L/((i:ℝ)+j) :=
    div_nonneg (five_credit_nn _ _) (by positivity)
  have hy : 0 < fiveRatio (r-2*i) (i-j) := by unfold fiveRatio; positivity
  dsimp only
  rw [five_ratio_cost,fiveLimit,Nat.cast_sub hd.le]
  have hx : (1+fiveFee L)*fiveCost (r-2*i) (i-j) ≤ fiveBase k s (r-2*i) (r-i) t j +
      fiveCredit k L/((i:ℝ)+j) := by
    linarith only [mul_le_mul_of_nonneg_right (five_fee_scale hl) hh,he,hb,hh]
  linarith only [mul_le_mul_of_nonneg_right hx
    (mul_nonneg (sq_nonneg ((i:ℝ)-j)) hy.le)]

end Patterns.Weighted.AxisFlow
