import Patterns.AxisFlowLead

/-!
# Changes of the unmarked single-step fraction

Cassini also gives an exact formula for the change
between neighboring even rows. That change costs
at most one premium divided by the activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem lead_factor (m : Model Z) (hb : m.boundary = 0) (hi : (i+1)%2=1) :
    lead m i = (1+scaleLoss m (i+1))*lead m (i+1) := by
  apply mul_right_cancel₀ (mass_pos m (i+1)).ne'
  apply mul_right_cancel₀ (mass_pos m (i+2)).ne'
  have hl := congrArg (· * mass m (i+2)) (lead_mul m i)
  have hu := congrArg (· * ((1+scaleLoss m (i+1))*mass m (i+1))) (lead_mul m (i+1))
  linarith only [hl,hu,congrArg (m.p * ·) (odd_product m hb hi)]

theorem lead_jump (m : Model Z) (hb : m.boundary = 0) (hi : (i+2)%2=1) :
    (m.z/m.p^2)*(lead m (i+2)-lead m i)*(1+scaleLoss m (i+2)) = scaleLoss m (i+2) := by
  have he := lead_rule m i
  have ht := lead_rule m (i+1)
  have hu := lead_factor m hb hi
  apply mul_right_cancel₀ (lead_pos m (i+2)).ne'
  have hg : (m.z/m.p^2)*(lead m (i+2)-lead m i)*lead m (i+1) =
      lead m (i+1)-lead m (i+2) := by linarith only [he,ht]
  rw [mul_assoc ((m.z/m.p^2)*(lead m (i+2)-lead m i)),← hu,hg,hu]
  ring

theorem lead_change (m : Model Z) (hb : m.boundary = 0) (hi : (i+2)%2=1)
    (hx : 700 ≤ m.z/m.p^2) :
    700*(lead m (i+2)-lead m i) ≤ premium m (i+2) := by
  have h := lead_jump m hb hi
  have ht := loss_nn m (i+2)
  have hc : 0 < 1+scaleLoss m (i+2) := by positivity
  have hd : 0 ≤ lead m (i+2)-lead m i := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < m.z/m.p^2 by linarith)
    exact nonneg_of_mul_nonneg_left (ht.trans h.ge) hc
  rw [premium,le_div_iff₀ hc]
  linarith only [h,mul_le_mul_of_nonneg_right hx (mul_nonneg hd hc.le),
    mul_le_mul_of_nonneg_right (odd_monomers m hb hi) ht]

end Patterns.Weighted.AxisFlow
