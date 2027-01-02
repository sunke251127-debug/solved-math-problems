import Patterns.AxisFlowPivotBalanceGap

/-!
# A test using nonnegative weights on hit totals

For each total number of hits choose one nonnegative coefficient.
The diagonal and unordered pair tests then give a strict gap, including
when the central coefficient of an individual hit count is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def SpreadTest (c : Center) (b : Coeffs) : Prop :=
  ∀ i j, j ≤ i →
    let S := raisedCenter c i
    let T := raisedCenter c j
    ((c.k:ℝ)+1)*S.excess T ≤
      slotSlope c.k j*(((i:ℝ)-j)^2/i*(S.prev*T.mid))+
        (1/3+b (i+j)*hitSpread i j)*(S.mid*T.mid)

theorem center_hit_tail (c : Center) (i : ℕ) (hi : slotsAt c < i) :
    hitCoeff c c.k i=0 := by
  unfold slotsAt at hi
  exact hit_zero (by omega)

theorem SpreadTest.balance (h : SpreadTest c F) :
    HitBalance c.k (scoreLift (orderAt c)/3) (1/3)
      (fun i j => F (i+j)*hitSpread i j)
      (liftLeft c) (hitCoeff c c.k) (hitCoeff c (c.k+1)) := by
  let g := hitCoeff c c.k
  have hs := (score_lift_pos (lift_order_pos c)).le
  obtain ⟨_,hl,hu⟩ := slot_range c
  have he (i j : ℕ) (hi : j ≤ i) :
      ((c.k:ℝ)+1)*hitMinor (liftLeft c) g (hitCoeff c (c.k+1)) i j ≤
      scoreLift (orderAt c)/3*hitCross (prior g) g i j+
        (1/3+F (i+j)*hitSpread i j)*(g i*g j) := by
    have hh := h i j hi
    dsimp only [raisedCenter,centerSlice,ScoreSlice.raised,ScoreSlice.excess] at hh
    rcases eq_or_lt_of_le hi with rfl|hj
    · simp only [hitCross,sub_self,zero_mul,mul_zero,show (0:ℝ)^2=0 by norm_num,
        zero_div,zero_add] at hh ⊢
      unfold hitMinor liftLeft g
      linarith only [hh]
    have hp := (all_hit_ulc c).slot_price (by omega : slotsAt c ≤ c.k+1)
      (hit_nn c c.k) (center_hit_tail c) hj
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

theorem SpreadTest.second (h : SpreadTest c F) (hb : ∀ i, 0 ≤ F i)
    (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    (2-z)/3 < c.gap z := by
  obtain ⟨_,hl,hu⟩ := slot_range c
  exact h.balance.second ((all_hit_ulc c).plain_credit (hit_nn c c.k) (center_hit_tail c)
    (by omega) hb) hk hz hi

end Patterns.Weighted.AxisFlow
