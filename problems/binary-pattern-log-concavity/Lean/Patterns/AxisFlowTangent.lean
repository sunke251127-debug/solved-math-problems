import Patterns.AxisFlowPremium

/-!
# A tangent bound with all double-step weights fixed

Reducing the single weight by a fraction δ loses
at most δ times the total marked-single count. The
two-step induction keeps the first-order term exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem mass_tangent (m : Model Z) (hb : m.boundary = 0) (hd : 0 ≤ δ) (hu : δ < 1)
    (i : ℕ) :
    mass m i - δ*monoMass m i ≤ reduced (m.p*(1-δ)) m.z i := by
  have hp := zero_lt_one.trans_le m.hp
  have hx := mul_pos hp (sub_pos.mpr hu)
  induction i using Nat.twoStepInduction with
  | zero => simp [monoMass_zero,mass,reduced_zero]
  | one =>
    rw [monoMass_one m hb,mass.eq_2,hb,reduced_one]
    exact le_of_eq (by ring)
  | more i ih ih' =>
    rw [monoMass_step,mass.eq_3 m i,reduced_step hx]
    linarith only [mul_le_mul_of_nonneg_left ih m.hz,
      mul_le_mul_of_nonneg_left ih' hx.le,
      mul_nonneg (mul_nonneg hp.le (sq_nonneg δ)) (monoMass_nonneg m hb (i+1))]

theorem tangent_loss (m : Model Z) (hb : m.boundary = 0) (hd : 0 ≤ δ) (hu : δ < 1)
    (i : ℕ) (hh : δ*monomers m i ≤ 1) :
    loss i (m.z/(m.p*(1-δ))^2)*(1-δ*monomers m i)^2 ≤ scaleLoss m i := by
  have hp := mul_pos (zero_lt_one.trans_le m.hp) (sub_pos.mpr hu)
  have he : (1-δ*monomers m i)*mass m i ≤ reduced (m.p*(1-δ)) m.z i := by
    rw [sub_mul,one_mul,mul_assoc,monomers_mul]
    exact mass_tangent m hb hd hu i
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mass_pos m i))
  rw [mul_assoc,← mul_pow,scale_mass m hb,← reduced_loss hp m.hz]
  have hl : 0 ≤ loss i (m.z/(m.p*(1-δ))^2) := by
    have := m.hz
    unfold loss
    positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hh)
    (mass_pos m i).le) he 2) hl

theorem tangent_square (hx : 0 ≤ x) (hu : x ≤ 1/6) :
    1 ≤ (1-x)^2*(1+2*x+4*x^2) := by
  linarith only [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1-6*x),sq_nonneg (x^2)]

theorem tangent_shift (m : Model Z) (hb : m.boundary = 0) (hd : 0 ≤ δ) (hu : δ < 1)
    (i : ℕ) (hh : δ*monomers m i ≤ 1/6) :
    1+loss i (m.z/(m.p*(1-δ))^2) ≤
      (1+scaleLoss m i)*(1+premium m i*(2*δ+4*monomers m i*δ^2)) := by
  have ht := loss_nn m i
  have ha : 0 ≤ δ*monomers m i := mul_nonneg hd (div_nonneg
    (monoMass_nonneg m hb i) (mass_pos m _).le)
  have he := tangent_loss m hb hd hu i (hh.trans (by norm_num))
  have hl : 0 ≤ loss i (m.z/(m.p*(1-δ))^2) := by
    have := m.hz
    unfold loss
    positivity
  have hv : (1+scaleLoss m i)*premium m i = monomers m i*scaleLoss m i :=
    mul_div_cancel₀ _ (by positivity : 1+scaleLoss m i ≠ 0)
  rw [mul_add (1+scaleLoss m i),← mul_assoc (1+scaleLoss m i) (premium m i),hv]
  linarith only [mul_le_mul_of_nonneg_left (tangent_square ha hh) hl,
    mul_le_mul_of_nonneg_right he (show 0 ≤ 1+2*(δ*monomers m i)+4*(δ*monomers m i)^2
      by positivity)]

end Patterns.Weighted.AxisFlow
