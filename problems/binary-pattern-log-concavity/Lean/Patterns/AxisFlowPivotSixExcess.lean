import Patterns.AxisFlowPivotPlacement

/-!
# The discounted forward cost at width six

The retained placement ratio supplies precisely the factor
needed by the four moment comparisons.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.six_ahead (F : PairFrame 6 k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart 6 s r i a+t)
    (hv : n=sliceStart 6 s w j a+(v+2)) :
    (raisedRaw 6 s n r i a).lo*(raisedRaw 6 s n w j a).hi ≤
      SixMoment.ahead (r-2*i:ℕ) t (i-j:ℕ)*
        ((raisedRaw 6 s n r i a).mid*(raisedRaw 6 s n w j a).mid) := by
  have he := (F.direct_range (by decide) ht hv).2.1
  have hj := F.lt
  have hk := F.free
  have hb := F.left_le
  have hw := F.near
  have h₁ : r-2*i-1+2*(i-j) ≤ s := by omega
  have h₂ : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
  have h₃ : v ≤ t+(6-2)*(i-j) := by omega
  have hh := WindowSlope.factor (by decide : 5 ≤ 6) (F.score.trans hk) h₁ h₂ h₃
  rw [show ((6:ℕ):ℝ)-2=4 by norm_num] at hh
  exact F.placed_transfer hr ht hv hh

theorem PairFrame.six_excess (F : PairFrame 6 k s r w i j)
    (hl : (raisedRaw 6 s n r i a).forward (raisedRaw 6 s n w j a))
    (ht : n=sliceStart 6 s r i a+t) :
    let S := raisedRaw 6 s n r i a
    let T := raisedRaw 6 s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*(moveCost t 4/SixMoment.multiplier (r-2*i:ℕ) t))*
      (S.mid*T.mid) := by
  obtain ⟨hr,_,_,hh⟩ := F.raised_forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart 6 s w j a+(v+2) := by omega
  obtain ⟨hS,hT⟩ := F.raised a n
  have hj := F.lt
  have hm := F.raised_middle hl ht
  have ha := F.six_ahead hr ht hv'
  dsimp only
  rw [← Nat.cast_sub hj.le]
  refine hS.direct_lower hT hm hl ha (SixMoment.price ?_ ?_ (by positivity) ?_)
  · exact_mod_cast (show 0 < r-2*i by omega)
  · exact_mod_cast (show 1 ≤ i-j by omega)
  apply le_of_mul_le_mul_right _ hm
  rw [one_mul]
  exact (le_of_lt hl).trans ha

end Patterns.Weighted.AxisFlow
