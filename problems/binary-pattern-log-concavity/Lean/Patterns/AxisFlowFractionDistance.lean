import Patterns.AxisFlowRatioBand
import Patterns.AxisFlowLead

/-!
# A relative estimate for the ordinary branch

Measure the error against the actual branch
probability. This lets the recurrence absorb it
even if ordinary steps are very unlikely.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem fraction_distance (ht : 0 ≤ t) (hu : t ≤ 1/4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : (1-4/3*t)*x ≤ y) (h₂ : (1-4/3*t)*y ≤ x) :
    2/3*x ≤ y ∧ y ≤ 3/2*x ∧ |y-x| ≤ 2*t*y := by
  have hl : 2/3*x ≤ y := by linarith only [h₁,mul_le_mul_of_nonneg_right hu hx]
  have hh : y ≤ 3/2*x := by linarith only [h₂,mul_le_mul_of_nonneg_right hu hy]
  refine ⟨hl,hh,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_left hl ht]
  linarith only [h₂,mul_nonneg ht hy]

theorem LongRange.distance (h : LongRange p n r s) (m : Model Z)
    (hw : m.p=(p:ℝ)) (hi : i ≤ r) :
    2/3*lead m i ≤ conditional m p n i s ∧
    conditional m p n i s ≤ 3/2*lead m i ∧
    |conditional m p n i s-lead m i| ≤ 2*loadFactor p n s*conditional m p n i s := by
  obtain ⟨hl,hu⟩ := h.ratio m hw hi
  exact fraction_distance h.load_pos.le h.small (lead_pos m i).le
    (h.cond_bounds m hi).1.le hl hu

theorem LongRange.parity (h : LongRange p n r s) (m : Model Z)
    (hw : m.p=(p:ℝ)) (hb : m.boundary ≤ 1) (hx : 700 ≤ m.z/m.p^2)
    (hv : 0 < v) (hu : v ≤ 1/25) (he : (1+(m.z/m.p^2)*v)*v = 1) (hi : i ≤ r) :
    (i%2=0 → 2/3*v ≤ conditional m p n i s) ∧
    (i%2=1 → conditional m p n i s ≤ 3/2*v) := by
  obtain ⟨hl,hh,_⟩ := h.distance m hw hi
  obtain ⟨h₁,h₂⟩ := lead_split m hb hx hv hu he i
  exact ⟨fun hf => (mul_le_mul_of_nonneg_left (h₁ hf) (by norm_num : (0:ℝ) ≤ 2/3)).trans hl,
    fun hf => hh.trans (mul_le_mul_of_nonneg_left (h₂ hf) (by norm_num))⟩

end Patterns.Weighted.AxisFlow
