import Patterns.AxisFlowTransportDirectBudget

/-!
# A direct certificate for all four directions

The hypotheses quantify only over the number of remaining slots,
the two hit indices and a single nonnegative length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem direct_off (hp : 5 ≤ c.p) (hk : 4 ≤ c.k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate c.p A)
    (hf : DirectCertificate c.p c.k (orderAt c) A B) : OffHits c A B := by
  apply off_of_frame (by omega) (by omega)
  intro r w i j F
  apply F.interior _ _ hp ha hb he
  · intro h hn _
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.direct_pay hp h ht hf
  intro h hi _
  exact F.shift_pay hp ha hb (he.shift hp ha) hi h

theorem direct_gap (hp : 5 ≤ c.p) (hk : 4 ≤ c.k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate c.p A)
    (hf : DirectCertificate c.p c.k (orderAt c) A B)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(A*z+B/4) ≤ c.gap z :=
  (direct_off hp hk ha hb he hf).gap ha hb hz hi

end Patterns.Weighted.AxisFlow
