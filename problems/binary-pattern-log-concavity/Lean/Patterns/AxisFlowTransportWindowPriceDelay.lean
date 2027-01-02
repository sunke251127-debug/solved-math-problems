import Patterns.AxisFlowTransportWindowLast

/-!
# A price comparison at distance p−2

The short window covers the initial case. Past the first
exclusion, compare with one fewer bounded part to control the
last coefficient uniformly, including q = 0.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_last_bound (hp : 1 ≤ p) (s q t : ℕ) :
    (1-boxRatio p (s+1) q (t+1))*(1-windowShare p s q t) ≤
      windowLast p s (q-1) (t+1) := by
  rw [window_last_eq hp]
  apply mul_le_mul
  · exact sub_le_sub_left (box_ratio_added hp (by omega : q ≤ q-1+1) _ _) _
  · exact sub_le_sub_left ((window_share_time hp s (q-1) (Nat.le_succ t)).trans
      (window_share_gate hp (Nat.sub_le q 1) _ _)) _
  · exact sub_nonneg.mpr (window_share_le _ _ _ _)
  exact sub_nonneg.mpr (box_ratio_below hp (by omega : 1 ≤ s+1) _ _).le

theorem window_price_delay (hp : 2 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    ((s:ℝ)+1)*(windowPrice p s q t-windowPrice p s (q+2) (t+(p-2))) ≤
      windowPrice p s q t*windowLast p s (q-1) t := by
  have hp' : 1 ≤ p := by omega
  have hw := window_price_pos hp' s q t
  by_cases ht : p ≤ t
  · obtain ⟨v,hv⟩ : ∃ v : ℕ, t=v+1 := ⟨t-1,by omega⟩
    subst t
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ht
    have he := window_price_step hp hs q v
    rw [show p-1+v=v+1+(p-2) by omega] at he
    linarith only [window_price_loss hp hs q hb.symm,
      mul_le_mul_of_nonneg_left he (show 0 ≤ (s:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left (window_last_bound hp' s q v) hw.le]
  have he := (window_price_early (lt_of_not_ge ht) s q).le.trans
    (window_price_one hp' s (q+2) (t+(p-2)))
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)).trans
    (mul_nonneg hw.le (window_last_nn _ _ _ _))

end Patterns.Weighted.AxisFlow
