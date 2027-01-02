import Patterns.AxisFlowDelayBoundary

/-!
# Sum the price depending on the smaller hit count

The price is used before the global hit inequality.
The exact slot ratio then reduces it to the common slope.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

def Balanced (c : Center) :=
  HitBalance c.k (scoreLift (orderAt c)*(4/27)) 0 (fun _ _ => 0)
    (liftLeft c) (hitCoeff c c.k) (hitCoeff c (c.k+1))

theorem cross_bound (c : Center) (hj : j < i) :
    charge c.k j*(((i:ℝ)-j)^2/i*(prior (hitCoeff c c.k) i*hitCoeff c c.k j)) ≤
      4/27*hitCross (prior (hitCoeff c c.k)) (hitCoeff c c.k) i j := by
  obtain ⟨_,hl,hu⟩ := slot_range c
  by_cases hh : j ≤ c.k+1
  · rw [charge,min_eq_left hh]
    linarith only [(all_hit_ulc c).slot_price (by omega : slotsAt c ≤ c.k+1)
      (hit_nn c c.k) (center_hit_tail c) hj]
  rw [hitCross,center_hit_tail c j (by omega),center_hit_tail c i (by omega)]
  simp

theorem balanced (hh : ∀ i j, j < i →
    ScoreSlice.Pays c.k i j (charge c.k j) 0 (raisedCenter c i) (raisedCenter c j)) :
    Balanced c := by
  let g := hitCoeff c c.k
  have hs := (score_lift_pos (lift_order_pos c)).le
  have he (i j : ℕ) (hi : j ≤ i) :
      ((c.k:ℝ)+1)*hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) i j ≤
      scoreLift (orderAt c)*(4/27)*hitCross (prior g) g i j := by
    rcases hi.eq_or_lt with h|hj
    · subst j
      simp only [hitCross,sub_self,zero_mul,mul_zero,hitMinor]
      unfold g
      linarith only [mul_le_mul_of_nonneg_left (lift_diagonal c i)
        (show 0 ≤ (c.k:ℝ)+1 by positivity)]
    have ht := (ScoreSlice.pays_iff (by omega : 1 ≤ i)).mp (hh i j hj)
    have hp := cross_bound c hj
    simp only [raisedCenter,ScoreSlice.raised,centerSlice,ScoreSlice.excess,
      zero_div,zero_mul,zero_add,add_zero] at ht
    unfold hitMinor liftLeft g
    unfold hitCross at hp ⊢
    simp only [hit_prior_at _ (by omega : 1 ≤ i)] at hp ⊢
    linarith only [ht,mul_le_mul_of_nonneg_left hp hs]
  intro i j
  simp only [zero_add,zero_mul,add_zero]
  rcases le_total j i with h|h
  · exact he i j h
  have hx : hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) i j =
      hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) j i := by unfold hitMinor; ring
  unfold g at hx
  rw [hx,hit_cross_symm _ _ i j]
  exact he j i h

end SlotDelay

end Patterns.Weighted.AxisFlow
