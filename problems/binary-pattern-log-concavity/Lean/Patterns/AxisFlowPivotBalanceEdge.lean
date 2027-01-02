import Patterns.AxisFlowPivotSamePay

/-!
# Boundary cases for the signed comparison

If the larger hit index has zero central coefficient the signed term
vanishes. A positive central entry on the other side guarantees that
the finite slot slope is at least one third.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.five_zero (F : PairFrame 5 k s r w i j) (L : ℝ)
    (hm : (raisedRaw 5 s n r i a).mid=0) :
    (raisedRaw 5 s n r i a).Balanced k i j L (raisedRaw 5 s n w j a) := by
  obtain ⟨hp,_,_,_,hi⟩ := F.ranges
  have h₀ : ScoreSlice.Pays k i j (1/3) 0 (raisedRaw 5 s n r i a) (raisedRaw 5 s n w j a) := by
    apply F.raised_pay n a (by norm_num) le_rfl
    · intro h hn
      have hh := F.raised_forward_ready h hn
      rw [hm,mul_zero] at hh
      exact (lt_irrefl _ hh).elim
    · intro h hr
      have hh := F.raised_reverse_ready h hr
      rw [hm,mul_zero] at hh
      exact (lt_irrefl _ hh).elim
    · exact fun h hn => F.short_five_edge h hn
    exact fun h hr => F.fifth_edge (by decide) h hr
  have h := (ScoreSlice.pays_iff hi).mp h₀
  simp only [ScoreSlice.Balanced,hm,zero_mul,mul_zero,add_zero,zero_div] at h ⊢
  apply h.trans
  obtain ⟨hS,hT⟩ := F.raised a n
  rcases hT.center.eq_or_lt with ht|ht
  · simp only [← ht,mul_zero,le_refl]
  have hw := F.right_le
  have hj := ((raised_mid hp).mp ht).1
  exact mul_le_mul_of_nonneg_right (slot_slope_lower (by omega))
    (mul_nonneg (by positivity) (mul_nonneg hS.previous hT.center))

end Patterns.Weighted.AxisFlow
