import Patterns.AxisFlowAlternating

/-!
# Cancellation across the last two steps

The extra factor of the small even-row fraction
cancels the reciprocal fixed point. The total cost
for the two increments is at most four fifths of p
times the relative load.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem pair_price {P q : ℝ} (hp : 0 ≤ P) (ht : 0 ≤ t) (hs : t ≤ 1/4)
    (hv : 0 < v) (hu : v ≤ 1/25) (hq : q ≤ 3/2*v) :
    2*P*t*q+P*t^2/2+q*errorRadius P t v ≤ 4/5*P*t := by
  have hm := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ P*t^2/v)
  rw [mul_assoc (3/2:ℝ),mul_div_cancel₀ _ hv.ne'] at hm
  rw [errorRadius]
  linarith only [hm,mul_le_mul_of_nonneg_right hs (show 0 ≤ P*t by positivity),
    mul_le_mul_of_nonneg_right hq (show 0 ≤ P*t by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ P*t by positivity)]

theorem LongRange.odd_advance (h : LongRange p n (i+1) s) (m : Model Z)
    (hw : m.p=(p:ℝ)) (hb : m.boundary ≤ 1) (hx : 700 ≤ m.z/m.p^2)
    (ho : (i+1)%2=1) :
    baseline m i+baseline m (i+1)-4/5*p*loadFactor p n s ≤
      freeMean (tier m p n i 0) s-freeMean (tier m p n (i+2) 0) s := by
  obtain ⟨v,hv,hu,he⟩ := small_fixed hx
  have hl := (h.alternating m hw hb hx hv hu he (Nat.le_succ i)).1 (by omega)
  have hh := (h.error_step m hw hb le_rfl).1
  have hq := (h.parity m hw hb hx hv hu he le_rfl).2 ho
  have hp := pair_price (Nat.cast_nonneg (α:=ℝ) p) h.load_pos.le h.small hv hu hq
  have ht := mul_le_mul_of_nonneg_left hl (h.cond_bounds m le_rfl).1.le
  unfold meanError decline at hh ht
  linarith only [hh,hp,ht]

end Patterns.Weighted.AxisFlow
