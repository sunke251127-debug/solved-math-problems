import Patterns.AxisFlowDelayBalance

/-!
# Passing from a pair of cuts to the original center

The price depends only on the smaller hit count
and is unchanged by merging the Joint.boundary choices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem of_cut (hk : 2 ≤ c.k) (hh : ∀ i j, j < i → ∀ e h, e ≤ Joint.boundary c → h ≤ Joint.boundary c →
    ScoreSlice.Pays c.k i j (charge c.k j) 0 (raisedCut c e i) (raisedCut c h j)) : Balanced c := by
  apply balanced
  intro i j hij
  rw [raised_split hk,raised_split hk]
  have h0 := hh i j hij 0 0 (Nat.zero_le _) (Nat.zero_le _)
  by_cases hb : Joint.boundary c=0
  · rw [hb,Nat.cast_zero]
    simpa only [ScoreSlice.merge,zero_mul,add_zero] using h0
  have h1 : 1 ≤ Joint.boundary c := by omega
  have h01 := hh i j hij 0 1 (Nat.zero_le _) h1
  have h10 := hh i j hij 1 0 h1 (Nat.zero_le _)
  have h11 := hh i j hij 1 1 h1 h1
  exact (h0.right h01 (Nat.cast_nonneg _)).left (h10.right h11 (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem of_frame (hp : 4 ≤ c.p) (hk : 4 ≤ c.k)
    (hh : ∀ r w i j, PairFrame c.p c.k (orderAt c) r w i j →
      ScoreSlice.Pays c.k i j (charge c.k j) 0 (raisedRaw c.p (orderAt c) c.n r i (offset c))
        (raisedRaw c.p (orderAt c) c.n w j (offset c))) : Balanced c := by
  apply of_cut (by omega)
  intro i j hij e f he hf
  exact hh _ _ _ _ (cut_frame hp hk hij he hf)

theorem raise_price {S T : ScoreSlice} (hs : S.Sound) (ht : T.Sound)
    (h : ScoreSlice.Pays k i j (4/27) 0 S T) :
    ScoreSlice.Pays k i j (charge k j) 0 S T := by
  unfold ScoreSlice.Pays at h ⊢
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) ht.center)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (charge_lower k j) (by positivity)) hs.previous) le_rfl

theorem gap (hb : Balanced c) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-4*z/27 ≤ c.gap z := by
  have hs := lift_order_pos c
  have hc : HitCredit (c.k+2) (hitCoeff c c.k) (fun _ _ => 0) := by
    intro x hx
    simp [hitGrid]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [Center.gap,mul_assoc,sub_mul 1,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_left _ (score_lift_pos hs)
  unfold Balanced at hb
  linarith only [hb.row hc hz,congrArg (fun u : ℝ => u*c.row z c.k^2)
    (score_lift_constant hs c.k)]

end SlotDelay

end Patterns.Weighted.AxisFlow
