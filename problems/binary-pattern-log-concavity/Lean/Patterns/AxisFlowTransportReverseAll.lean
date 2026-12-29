import Patterns.AxisFlowTransportReverseScalar

/-!
# Closing the reverse scalar test

The reverse comparison is uniform over the second hit, both boundaries,
and the entire length support. Only the two numerical alternatives remain.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem reverse_cost_mul (k q : ℕ) :
    ((q:ℝ)+1)*(q+2)*((k:ℝ)+1)^2*reverseCost k q =
      9*((k:ℝ)+1)^2+75*((q:ℝ)+2)*(k+1) := by
  unfold reverseCost
  field_simp <;> ring

theorem reverse_rate_floor (hp : 5 ≤ p) (hs : 16 ≤ s) (ha : 0 ≤ A)
    (hm : k+1 ≤ 2*(m+1)) (q t : ℕ) :
    13/30*(A*(p:ℝ)^2)*((k:ℝ)+1)^2 ≤ A*((k:ℝ)+1)*(m+1)*prevRate p s q t := by
  have hh : (k:ℝ)+1 ≤ 2*((m:ℝ)+1) := by exact_mod_cast hm
  have he := mul_le_mul hh (prev_rate_floor hp hs q t) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ A*((k:ℝ)+1) by positivity)]

theorem reverse_certificate (hp : 5 ≤ p) (hs : 16 ≤ s) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ReverseRate p A B) (k : ℕ) : ReverseCertificate p k s A B := by
  intro q m t hq hm
  rw [ScoreBudget,reverse_cost_mul]
  exact (he.scalar hp hb hq).trans (add_le_add (reverse_rate_floor hp hs ha hm q (t+2)) le_rfl)

theorem off_of_forward (hp : 5 ≤ c.p) (hk : 16 ≤ c.k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate c.p A) (hu : ReverseRate c.p A B)
    (hf : ForwardCertificate c.p c.k (orderAt c) A B) : OffHits c A B := by
  exact off_of_certificates hp (by omega) ha hb he hf
    (reverse_certificate hp (hk.trans (slot_range c).2.1) ha hb hu _)

end Patterns.Weighted.AxisFlow
