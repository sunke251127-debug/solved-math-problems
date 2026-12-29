import Patterns.AxisFlowPivotSingleCost

/-!
# A uniform reverse comparison for every residual length

The single gate order gives the sharp slot factor needed here.
The bound on the previous hit holds at every residual length, including
the first two positions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_reverse_budget (hs : 4 ≤ s) (hj : j ≤ k+1)
    (hd : 1 ≤ d) (hm : m=q+d+j) (hk : k ≤ q+2*(d+j)+1) (t : ℕ) :
    ScoreBudget 5 k s q m t (scoreLift s*slotSlope k j) 0 (fiveCost q d) := by
  have hh := five_slots hd hm hk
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
  rw [ScoreBudget,fiveCost,slotSlope,zero_mul,zero_mul,add_zero]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)+1 by positivity),
    show 0 ≤ ((m:ℝ)+1)*(q+1+2*d) by positivity]

theorem PairFrame.five_reverse (F : PairFrame 5 k s r w i j) (hr : 2*i ≤ r)
    (hl : (raisedRaw 5 s n r i a).reverse (raisedRaw 5 s n w j a)) :
    ScoreSlice.Pays k i j (slotSlope k j) 0 (raisedRaw 5 s n r i a) (raisedRaw 5 s n w j a) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range hl).2.1
  have ht' : n=sliceStart 5 s r i a+(t+2) := by omega
  obtain ⟨hS,hT⟩ := F.raised a n
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart 5 s w j a ≤ n by omega)
  have hh := F.lt
  have hw := F.near
  have h₁ := F.left
  have h₂ := F.left_le
  have hs := (raised_mid (s:=s) (n:=n) (r:=r) (i:=i) (a:=a) (by decide : 2 ≤ 5)).mpr
    ⟨hr,by omega⟩
  have hu := (raised_mid (s:=s) (n:=n) (r:=w) (i:=j) (a:=a) (by decide : 2 ≤ 5)).mpr
    ⟨by omega,by omega⟩
  have he := five_ratio_cost (r-2*i) (i-j)
  rw [Nat.cast_sub hh.le] at he
  refine ScoreSlice.of_excess hT (hS.direct_upper hT (mul_pos hs hu) hl
    (F.five_shift hr ht' hv) he.le) ?_
  exact exact_raised_allowance (by decide) (by omega) hr ht'
    (five_reverse_budget (j:=j) (d:=i-j) (k:=k) (q:=r-2*i) (m:=r-i)
      (F.score.trans F.free) (by omega) (by omega) (by omega) (by omega) _)

end Patterns.Weighted.AxisFlow
