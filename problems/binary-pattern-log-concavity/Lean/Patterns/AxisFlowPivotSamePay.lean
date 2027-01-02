import Patterns.AxisFlowPivotPaceEqual

/-!
# The diagonal part of the signed coefficient test

In a pair of equal hit counts the signed term subtracts precisely the
length correction, except at zero hits where nothing is subtracted.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem same_weight (k i : ℕ) (L : ℝ) :
    -(((k:ℝ)+1)*fiveCredit k L) ≤ fiveWeight k L (i+i)*hitSpread i i := by
  rw [fiveWeight,hitSpread,sub_self,Nat.cast_add]
  by_cases hi : i=0
  · subst i
    simp only [Nat.cast_zero,add_zero,div_zero,zero_mul]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (five_credit_nn _ _))
  have hh : 0 < i := Nat.pos_of_ne_zero hi
  apply le_of_eq
  field_simp
  ring

theorem same_pay {S T : ScoreSlice} (hS : S.Sound) (hT : T.Sound)
    (hc : S.excess T ≤ -fiveCredit k L*(S.mid*T.mid)) (i : ℕ) :
    S.Balanced k i i L T := by
  rw [ScoreSlice.Balanced,sub_self,show (0:ℝ)^2=0 by norm_num,zero_div,zero_mul,mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_right (same_weight k i L) (mul_nonneg hS.center hT.center),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem five_same_pay (hk : k ≤ s) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw₀ : 1 ≤ w)
    (hw : r ≤ w+1) (hw' : w ≤ r+1) (hb : r ≤ s+1) (he : w ≤ s+1)
    (hm : ∀ t v, n=sliceStart 5 s r i a+t → n=sliceStart 5 s w i a+v →
      (t:ℝ)+v ≤ 2*L) :
    (raisedRaw 5 s n r i a).Balanced k i i L (raisedRaw 5 s n w i a) := by
  have hp : 1 ≤ 5 := by decide
  have hS := raised_sound hp hs hr hb n i a
  have hT := raised_sound hp hs hw₀ he n i a
  refine same_pay hS hT ?_ _
  rcases (mul_nonneg hS.center hT.center).eq_or_lt with h|h
  · rw [← h,mul_zero]
    unfold ScoreSlice.excess
    linarith only [same_upper hp hs hr hw hb n i a,same_upper hp hs hw₀ hw' he n i a]
  have hp' : 2 ≤ 5 := by decide
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le
    ((raised_mid hp').mp (pos_of_mul_pos_left h hT.center)).2
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le
    ((raised_mid hp').mp (pos_of_mul_pos_right h hS.center)).2
  exact five_same_mix hk hs hr hw₀ hw hw' hb he ht hv (hm _ _ ht hv)

end Patterns.Weighted.AxisFlow
