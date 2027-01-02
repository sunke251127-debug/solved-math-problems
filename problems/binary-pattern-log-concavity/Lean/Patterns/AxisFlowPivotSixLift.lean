import Patterns.AxisFlowPivotSixPay

/-!
# The strict comparison from width six

Join the discounted estimate at width six with the
comparison for all larger widths. Low scores are covered
independently of the pairing.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem lift_six (hp : 6 ≤ c.p) (hk : 4 ≤ c.k) : LiftPairs c (1/3) 0 := by
  rcases eq_or_lt_of_le hp with he|he
  · apply lift_of_frame (by omega) hk
    intro r w i j F
    apply F.raised_pay _ _ (by norm_num) le_rfl
    · intro h hn
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
      rw [← he] at F h ht ⊢
      exact F.six_forward h ht
    · exact fun h hi => F.six_reverse hp hi h
    · exact fun h hn => F.pivot_edge hp h hn
    exact fun h hi => F.fifth_edge (by omega) h hi
  exact lift_seven he hk

theorem six_lift_gap (hp : 6 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-z/3 ≤ c.gap z := by
  linarith only [(lift_six hp hk).gap (by norm_num) le_rfl hz hi]

theorem second_six (hp : 6 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) ⟨by omega,c.hk⟩ hk hz hi
  exact (lift_six hp hk).second (by omega) hz hi

end Patterns.Weighted.AxisFlow
