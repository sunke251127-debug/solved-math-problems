import Patterns.AxisFlowPivotDelayUpper

/-!
# The reverse comparison retains the smaller cost

The scaled bound now fits the quarter-step square estimate.
This part only requires a width of at least five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.scaled_shift_excess (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2)) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*shiftPairCost k (r-2*i))*(S.mid*T.mid) := by
  obtain ⟨hS,hT⟩ := F.raised a n
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a ≤ n by omega)
  have hs := (raised_mid (s:=s) (n:=n) (r:=r) (i:=i) (a:=a) (by omega : 2 ≤ p)).mpr
    ⟨hr,by omega⟩
  have hh := F.lt
  have hw := F.near
  have hu := (raised_mid (s:=s) (n:=n) (r:=w) (i:=j) (a:=a) (by omega : 2 ≤ p)).mpr
    ⟨by omega,by omega⟩
  exact hS.direct_upper hT (mul_pos hs hu) hl
    (F.scaled_shift hp hr ht hv) (F.shift_cost hr)

theorem scaled_shift_slots (hk : 4 ≤ k) (hs : k ≤ s) (hu : s ≤ k+1)
    (hm : k+1+q ≤ 2*(m+1)) :
    4*((k:ℝ)+1)+5*(q+2) ≤ 10*scoreLift s*(m+1) := by
  have ha : (s:ℝ) ≤ k+1 := by exact_mod_cast hu
  have hb : 5 ≤ (k:ℝ)+1 := by exact_mod_cast (show 5 ≤ k+1 by omega)
  have he : (k:ℝ)+1+q ≤ 2*((m:ℝ)+1) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))
  rw [show 10*scoreLift s*((m:ℝ)+1)*s=10*(scoreLift s*s)*(m+1) by ring,
    score_lift_mul (by omega)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (s:ℝ)+1 by positivity),
    ha,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) s),Nat.cast_nonneg (α:=ℝ) q]

end Patterns.Weighted.AxisFlow
