import Patterns.AxisFlowSixSpreadMerge

/-!
# Summing the fixed-total estimates

Pass from the smaller hit count to the two orders of every pair using the slot price.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem balance (h : ∀ i j, j ≤ i → Balanced c.k i j (G (i+j)) (raisedCenter c i) (raisedCenter c j)) :
    HitBalance c.k (scoreLift (orderAt c)*(4/27)) 0
      (fun i j => weight c.k (G (i+j)) (i+j)*hitSpread i j)
      (liftLeft c) (hitCoeff c c.k) (hitCoeff c (c.k+1)) := by
  let g := hitCoeff c c.k
  have hs := (score_lift_pos (lift_order_pos c)).le
  have he (i j : ℕ) (hi : j ≤ i) :
      ((c.k:ℝ)+1)*hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) i j ≤
      scoreLift (orderAt c)*(4/27)*hitCross (prior g) g i j+
        (0+weight c.k (G (i+j)) (i+j)*hitSpread i j)*(g i*g j) := by
    have hh := h i j hi
    dsimp only [Balanced,raisedCenter,centerSlice,ScoreSlice.raised,ScoreSlice.excess] at hh
    rcases eq_or_lt_of_le hi with rfl|hj
    · simp only [hitCross,sub_self,zero_mul,mul_zero,show (0:ℝ)^2=0 by norm_num,
        zero_div,zero_add] at hh ⊢
      unfold hitMinor liftLeft g
      linarith only [hh]
    have hp := SlotDelay.cross_bound c hj
    unfold hitMinor liftLeft g
    unfold hitCross at hp ⊢
    simp only [hit_prior_at _ (by omega : 1 ≤ i)] at hp ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left hp hs]
  intro i j
  rcases le_total j i with hj|hj
  · exact he i j hj
  have hx : hitSpread i j = hitSpread j i := by unfold hitSpread; ring
  have hy : hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) i j =
      hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) j i := by unfold hitMinor; ring
  dsimp only
  rw [hy,hit_cross_symm _ _ i j,hx,Nat.add_comm i j,mul_comm (hitCoeff c c.k i)]
  exact he j i hj

end SixSpread

end Patterns.Weighted.AxisFlow
