import Patterns.AxisFlowHighCassini

/-!
# A tangent inequality for the tilted tiling mass

Move the tangent point by q after a single step.
A double step leaves it unchanged. At the mean
monomer count the linear error term vanishes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_transport (he : W ≤ X*Real.exp q) (u : ℝ) :
    W*Real.exp (u-q) ≤ X*Real.exp u := by
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (u-q)).le
  rwa [mul_assoc,← Real.exp_add,show q+(u-q)=u by ring] at hh

theorem high_tangent (m : Model Z) (hb : m.boundary=0)
    (hx : 0 < X) (he : m.p ≤ X*Real.exp q) (i : ℕ) (u : ℝ) :
    (1+u)*mass m i-q*monoMass m i ≤ Real.exp u*reduced X m.z i := by
  have hp := zero_lt_one.trans_le m.hp
  induction i using Nat.twoStepInduction generalizing u with
  | zero =>
    rw [mass.eq_1,monoMass_zero,reduced_zero]
    linarith only [Real.add_one_le_exp u]
  | one =>
    rw [mass.eq_2,hb,monoMass_one m hb,reduced_one]
    linarith only [high_transport he u,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-q)) hp.le]
  | more i ih ih' =>
    rw [mass.eq_3 m i,monoMass_step,reduced_step hx]
    have ha := mul_le_mul_of_nonneg_left (ih' (u-q)) hp.le
    have hh := mul_le_mul_of_nonneg_right (high_transport he u) (reduced_pos hx m.hz (i+1)).le
    linarith only [ha,hh,mul_le_mul_of_nonneg_left (ih u) m.hz]

theorem high_mass (m : Model Z) (hb : m.boundary=0)
    (hx : 0 < X) (he : m.p ≤ X*Real.exp q) (i : ℕ) :
    mass m i ≤ Real.exp (q*monomers m i)*reduced X m.z i := by
  have hh := high_tangent m hb hx he i (q*monomers m i)
  rw [add_mul,one_mul,mul_assoc,monomers_mul] at hh
  linarith only [hh]

theorem high_loss (m : Model Z) (hb : m.boundary=0)
    (hx : 0 < X) (he : m.p ≤ X*Real.exp q) (i : ℕ) :
    loss i (m.z/X^2) ≤ scaleLoss m i*Real.exp (2*q*monomers m i) := by
  have hm := pow_le_pow_left₀ (mass_pos m i).le (high_mass m hb hx he i) 2
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,
    show q*monomers m i+q*monomers m i = 2*q*monomers m i by ring] at hm
  have hn : 0 ≤ loss i (m.z/X^2) := by have := m.hz; unfold loss; positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mass_pos m i))
  apply (mul_le_mul_of_nonneg_left hm hn).trans_eq
  rw [mul_left_comm, reduced_loss hx m.hz,mul_comm (scaleLoss m i),
    mul_assoc _ (scaleLoss m i),scale_mass m hb]

end Patterns.Weighted.AxisFlow
