import Patterns.AxisFlowPivotTurnCost

/-!
# The corrected reverse comparison on positive middle entries

Use the ratio of the larger of the two outer products. If both are
below the central product use one as the common upper factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.five_pay_ratio (F : PairFrame 5 k s r w i j) (hr : 2*i ≤ r)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) (hy : 0 < Y)
    (hc : (1+fiveFee L)*(Y-1)^2 ≤ fiveLimit k s (r-2*i) (r-i) t i j L*Y) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    S.lo*T.hi ≤ Y*(S.mid*T.mid) → S.hi*T.lo ≤ Y*(S.mid*T.mid) →
    S.Balanced k i j L T := by
  intro S T hh hu
  have hj := F.lt
  have hw := F.near
  have hk := F.free
  have hr' := F.left_le
  have hw' := F.right_le
  obtain ⟨hp,hs,h₁,h₂,_⟩ := F.ranges
  have ht' : 0 < S.mid := (raised_mid hp).mpr ⟨hr,by omega⟩
  have hv' : 0 < T.mid := (raised_mid hp).mpr ⟨by omega,by omega⟩
  have hl : 0 ≤ L := by
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) v]
  exact F.balance_of_cost hr ht (five_discount hk hl hy hc hs h₁ h₂
    (by omega) (by omega) ht hv hm (mul_pos ht' hv') hh hu)

theorem PairFrame.five_pay_turn (F : PairFrame 5 k s r w i j) (hr : 2*i ≤ r)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    (S.lo*T.hi ≤ S.mid*T.mid ∨ S.lo*T.hi ≤ S.hi*T.lo) →
    S.Balanced k i j L T := by
  intro S T hh
  have hl : 0 ≤ L := by
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) v]
  have hb := F.left_le
  have hj := F.lt
  rcases le_or_gt (S.hi*T.lo) (S.mid*T.mid) with h|h
  · refine F.five_pay_ratio hr ht hv hm (by norm_num : (0:ℝ) < 1) ?_ ?_ ?_
    · rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_one]
      exact five_limit_nn F.ranges.2.1 (by omega) _ _ _ _ _
    · rw [one_mul]
      exact hh.elim id fun x => x.trans h
    rwa [one_mul]
  obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range
    (show S.reverse T from h)).2.1
  have hx := F.five_shift hr (by omega : n=sliceStart 5 s r i a+(b+2)) hv
  exact F.five_pay_ratio hr ht hv hm (by unfold fiveRatio; positivity) (F.five_turn hr hl t)
    ((hh.elim (fun x => x.trans h.le) id).trans hx) hx

end Patterns.Weighted.AxisFlow
