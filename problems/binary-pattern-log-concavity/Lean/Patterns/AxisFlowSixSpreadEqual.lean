import Patterns.AxisFlowSixSpreadForward

/-!
# The equal hit counts

Use one for the common ratio. Each cross term is bounded by the center product, including the cases of two different boundary cuts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem same_weight (k i : ℕ) (L : ℝ) :
    -(((k:ℝ)+1)*credit k L) ≤ weight k L (i+i)*hitSpread i i := by
  rw [weight,hitSpread,sub_self,Nat.cast_add]
  by_cases hi : i=0
  · subst i
    simp only [Nat.cast_zero,add_zero,div_zero,zero_mul]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (credit_nn _ _))
  have hh : 0 < i := Nat.pos_of_ne_zero hi
  apply le_of_eq
  field_simp
  ring

theorem same_pay {S T : ScoreSlice} (hS : S.Sound) (hT : T.Sound)
    (hc : S.excess T ≤ -credit k L*(S.mid*T.mid)) (i : ℕ) :
    Balanced k i i L S T := by
  rw [Balanced,sub_self,show (0:ℝ)^2=0 by norm_num,zero_div,zero_mul,mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_right (same_weight k i L) (mul_nonneg hS.center hT.center),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem equal (hk : k ≤ s) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw₀ : 1 ≤ w)
    (hw : r ≤ w+1) (hw' : w ≤ r+1) (hb : r ≤ s+1) (he : w ≤ s+1)
    (hm : ∀ t v, n=sliceStart 6 s r i a+t → n=sliceStart 6 s w i a+v →
      (t:ℝ)+v ≤ 2*L) :
    Balanced k i i L (raisedRaw 6 s n r i a) (raisedRaw 6 s n w i a) := by
  have hp : 1 ≤ 6 := by decide
  have hS := raised_sound hp hs hr hb n i a
  have hT := raised_sound hp hs hw₀ he n i a
  refine same_pay hS hT ?_ _
  rcases (mul_nonneg hS.center hT.center).eq_or_lt with h|h
  · rw [← h,mul_zero]
    unfold ScoreSlice.excess
    linarith only [same_upper hp hs hr hw hb n i a,same_upper hp hs hw₀ hw' he n i a]
  have hp' : 2 ≤ 6 := by decide
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le
    ((raised_mid hp').mp (pos_of_mul_pos_left h hT.center)).2
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le
    ((raised_mid hp').mp (pos_of_mul_pos_right h hS.center)).2
  have h₀ := hm _ _ ht hv
  have hl : 0 ≤ L := by
    linarith only [h₀,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) v]
  rw [← zero_sub]
  refine discount hk hl (by norm_num : (0:ℝ) < 1) (by norm_num)
    hs hr hw₀ hb he ht hv h₀ h ?_ ?_
  · rw [one_mul]
    exact same_upper hp hs hr hw hb n i a
  rw [one_mul,mul_comm _ (raisedRaw 6 s n w i a).lo,
    mul_comm _ (raisedRaw 6 s n w i a).mid]
  exact same_upper hp hs hw₀ hw' he n i a

end SixSpread

end Patterns.Weighted.AxisFlow
