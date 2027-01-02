import Patterns.AxisFlowTransportNineExcess

/-!
# Width nine at scores at least four

The reverse and boundary estimates apply directly. Use the
length and moment estimates for each remaining forward pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_hits (hp : c.p=9) (hk : 4 ≤ c.k) : OffHits c (8/9) 0 := by
  have ha : (0:ℝ) ≤ 8/9 := by norm_num
  have he : EdgeRate 9 (8/9) := Or.inr (by norm_num)
  apply off_of_frame (by omega) hk
  intro r w i j F
  rw [hp] at F ⊢
  apply F.interior _ _ (by decide) ha le_rfl he
  · intro h hn _
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.nine_pay h ht
  intro h hi _
  exact F.shift_pay (by decide) ha le_rfl (he.shift (by decide) ha) hi h

theorem nine_gap (hp : c.p=9) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(8/9*z) ≤ c.gap z := by
  simpa only [zero_div,add_zero] using
    (nine_hits hp hk).gap (by norm_num) le_rfl hz hi

end Patterns.Weighted.AxisFlow
