import Patterns.AxisFlowPivotPaceAverage

/-!
# The same hit count in two adjacent rows

The ordinary comparison proves the result when no length correction
is used. If either central entry vanishes it also forces both mixed
products to vanish, so residual lengths need only be specified in the
positive case.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem same_upper (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hw : r ≤ w+1) (hb : r ≤ s+1) (n i a : ℕ) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w i a
    S.lo*T.hi ≤ S.mid*T.mid := by
  have hh := core_gain hp (by omega : r-1 ≤ w) (by omega : r-1 ≤ s-1+1) n i a
  rw [show s-1+2=s+1 by omega,Nat.sub_add_cancel hs,Nat.sub_add_cancel hr,
    Nat.cast_sub hs,Nat.cast_one] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))
  simp only [raisedRaw,ScoreSlice.raised,rawSlice]
  rw [mul_assoc (scoreLift _),mul_right_comm,score_lift_mul hs]
  linarith only [hh]

theorem five_same_mix (hk : k ≤ s) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw₀ : 1 ≤ w)
    (hw : r ≤ w+1) (hw' : w ≤ r+1) (hb : r ≤ s+1) (he : w ≤ s+1)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w i a+v)
    (hm : (t:ℝ)+v ≤ 2*L) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w i a
    S.excess T ≤ -fiveCredit k L*(S.mid*T.mid) := by
  intro S T
  unfold ScoreSlice.excess
  rcases (five_credit_nn k L).eq_or_lt with h|h
  · rw [← h]
    linarith only [same_upper (by decide : 1 ≤ 5) hs hr hw hb n i a,
      same_upper (by decide : 1 ≤ 5) hs hw₀ hw' he n i a]
  have hx := five_mix_upper hs hr hw₀ hw hw' hb he ht hv
  have hy := five_mix_upper hs hw₀ hr hw' hw he hb hv ht
  have hz := mul_nonneg (raised_sound (by decide : 1 ≤ 5) hs hr hb n i a).center
    (raised_sound (by decide : 1 ≤ 5) hs hw₀ he n i a).center
  have hu := five_mix_price hk h (by unfold sliceStart at ht hv; omega : t ≤ v+1)
    (by unfold sliceStart at ht hv; omega) hm
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hu hz]

end Patterns.Weighted.AxisFlow
