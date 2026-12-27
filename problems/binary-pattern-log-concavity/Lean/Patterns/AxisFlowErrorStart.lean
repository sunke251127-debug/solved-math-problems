import Patterns.AxisFlowErrorStep

/-!
# Initial loss with an optional boundary

At the first step the mixture uses a zero-length
choice in place of the double step. Its mass is
included in the single-step probability estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem lead_initial (m : Model Z) :
    baseline m 0 = lead m 0*((m.p+1)/2) := by
  have hp := zero_lt_one.trans_le m.hp
  have hb := m.hb
  rw [baseline_start,lead,mass.eq_1,mass.eq_2]
  field_simp

theorem LongRange.error_start (h : LongRange p n r s) (m : Model Z) (hw : m.p=(p:ℝ)) :
    -(3*(p:ℝ)*loadFactor p n s) ≤ meanError m p n 0 s := by
  have hi := Nat.zero_le r
  have ht := h.load_pos.le
  have hp : (4:ℝ) ≤ p := by exact_mod_cast h.hp
  have hh := (abs_le.mp (h.distance m hw hi).2.2).1
  obtain ⟨hq,hu⟩ := h.cond_bounds m hi
  have ha := mul_le_mul_of_nonneg_left hu ht
  have hb := mul_le_mul_of_nonneg_right hp ht
  have he := mul_le_mul_of_nonneg_left (h.walk_band m hi).1 hq.le
  rw [meanError,h.decline_start,lead_initial,hw]
  linarith only [he,hb,ht,ha,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ (p:ℝ)+1 by positivity)]

end Patterns.Weighted.AxisFlow
