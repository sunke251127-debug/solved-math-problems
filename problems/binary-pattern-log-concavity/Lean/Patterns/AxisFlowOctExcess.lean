import Patterns.AxisFlowOctDiscount

/-!
# Forward excess at the two intermediate widths

The interval comparison for the window rate is multiplied
by the exact placement discount before bounding the excess.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem advance (F : PairFrame p k s r w i j)
    (hp : 8 ≤ p) (hu : p ≤ 9)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart p s r i a+t)
    (hv : n=sliceStart p s w j a+(v+2)) :
    (raisedRaw p s n r i a).lo*(raisedRaw p s n w j a).hi ≤
      ahead ((p:ℝ)-2) (r-2*i:ℕ) t (i-j:ℕ)*
        ((raisedRaw p s n r i a).mid*(raisedRaw p s n w j a).mid) := by
  have he := (F.direct_range (by omega) ht hv).2.1
  have hj := F.lt
  have hk := F.free
  have hb := F.left_le
  have hw := F.near
  have h₁ : r-2*i-1+2*(i-j) ≤ s := by omega
  have h₂ : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
  have h₃ : v ≤ t+(p-2)*(i-j) := by omega
  have hh := WindowSlope.factor (by omega : 5 ≤ p) (F.score.trans hk) h₁ h₂ h₃
  exact F.placed_transfer hr ht hv hh

theorem excess (F : PairFrame p k s r w i j)
    (hp : 8 ≤ p) (hu : p ≤ 9)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*(moveCost t ((p:ℝ)-2)/multiplier (r-2*i:ℕ) t))*
      (S.mid*T.mid) := by
  obtain ⟨hr,_,_,hh⟩ := F.raised_forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart p s w j a+(v+2) := by omega
  obtain ⟨hS,hT⟩ := F.raised a n
  have hj := F.lt
  have hm := F.raised_middle hl ht
  have ha := advance F hp hu hr ht hv'
  dsimp only
  rw [← Nat.cast_sub hj.le]
  refine hS.direct_lower hT hm hl ha (price ?_ ?_ ?_ ?_ (by positivity) ?_)
  · linarith only [show 8 ≤ (p:ℝ) by exact_mod_cast hp]
  · linarith only [show (p:ℝ) ≤ 9 by exact_mod_cast hu]
  · exact_mod_cast (show 0 < r-2*i by omega)
  · exact_mod_cast (show 1 ≤ i-j by omega)
  apply le_of_mul_le_mul_right _ hm
  rw [one_mul]
  exact (le_of_lt hl).trans ha

end EightNine

end Patterns.Weighted.AxisFlow
