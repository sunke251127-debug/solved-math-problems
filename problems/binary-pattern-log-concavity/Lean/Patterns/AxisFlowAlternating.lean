import Patterns.AxisFlowErrorStart

/-!
# Controlling only the needed side of the error

The lower estimate is needed on odd slot counts,
the upper estimate on even counts. The fixed point
pays the translation defect at each odd slot count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

def errorRadius (P t v : ℝ) := 3*P*t+P*t^2/v

theorem radius_lower {P q : ℝ} (hp : 0 ≤ P) (ht : 0 ≤ t) (hv : 0 < v)
    (hq : 2/3*v ≤ q) :
    2*P*t*q+P*t^2/2 ≤ q*errorRadius P t v := by
  have he := mul_le_mul_of_nonneg_right hq (show 0 ≤ P*t^2/v by positivity)
  rw [mul_assoc (2/3:ℝ),mul_div_cancel₀ _ hv.ne'] at he
  have hq' : 0 ≤ q := le_trans (by positivity) hq
  rw [errorRadius]
  linarith only [he,show 0 ≤ P*t*q by positivity,show 0 ≤ P*t^2 by positivity]

theorem LongRange.alternating (h : LongRange p n r s) (m : Model Z)
    (hw : m.p=(p:ℝ)) (hb : m.boundary ≤ 1) (hx : 700 ≤ m.z/m.p^2)
    (hv : 0 < v) (hu : v ≤ 1/25) (he : (1+(m.z/m.p^2)*v)*v = 1) (hi : i ≤ r) :
    (i%2=0 → -errorRadius p (loadFactor p n s) v ≤ meanError m p n i s) ∧
    (i%2=1 → meanError m p n i s ≤ errorRadius p (loadFactor p n s) v) := by
  have ht := h.load_pos
  have hn : 0 ≤ (p:ℝ)*loadFactor p n s^2/v := by positivity
  induction i with
  | zero =>
    refine ⟨fun _ => ?_,fun hh => by omega⟩
    rw [errorRadius]
    linarith only [h.error_start m hw,hn]
  | succ i ih =>
    have hh := h.error_step m hw hb hi
    have hh' := h.parity m hw hb hx hv hu he hi
    obtain ⟨h₁,h₂⟩ := h.cond_bounds m hi
    have h₃ := sub_nonneg.mpr h₂
    have hf := ih (by omega)
    constructor
    · intro ho
      have hr := radius_lower (Nat.cast_nonneg (α:=ℝ) p) ht.le hv (hh'.1 ho)
      linarith only [hh.1,hr,mul_le_mul_of_nonneg_left (hf.2 (by omega)) h₃]
    intro ho
    have hu' : 2*(p:ℝ)*loadFactor p n s ≤ errorRadius p (loadFactor p n s) v := by
      rw [errorRadius]
      linarith only [hn,show 0 ≤ (p:ℝ)*loadFactor p n s by positivity]
    linarith only [hh.2,mul_le_mul_of_nonneg_right hu' h₁.le,
      mul_le_mul_of_nonneg_left (hf.1 (by omega)) h₃]

end Patterns.Weighted.AxisFlow
