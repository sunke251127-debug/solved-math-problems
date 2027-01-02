import Patterns.AxisFlowUnmarked

/-!
# Odd loss as a difference of consecutive mean increments

The product of the two neighboring masses is the
square of the middle mass times one plus the loss.
The same relation for singles identifies the extra
term in the finite-length comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem mass_reduced (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    mass m i = reduced m.p m.z i := by
  have hp := zero_lt_one.trans_le m.hp
  induction i using Nat.twoStepInduction with
  | zero => rw [mass,reduced_zero]
  | one => rw [mass,hb,add_zero,reduced_one]
  | more i ih ih' => rw [mass,reduced_step hp,ih,ih']

theorem loss_nn (m : Model Z) (i : ℕ) : 0 ≤ scaleLoss m i := by
  have := m.hz
  unfold scaleLoss loss
  positivity

theorem premium_nn (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    0 ≤ premium m i := by
  have ht := loss_nn m i
  exact div_nonneg (mul_nonneg
    (div_nonneg (monoMass_nonneg m hb i) (mass_pos m i).le) ht) (by positivity)

theorem scale_mass (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    scaleLoss m i * mass m i ^ 2 = m.z^i := by
  rw [mass_reduced m hb]
  exact reduced_loss (zero_lt_one.trans_le m.hp) m.hz _

theorem odd_product (m : Model Z) (hb : m.boundary = 0) (hi : (i+1)%2=1) :
    mass m i*mass m (i+2) = (1+scaleLoss m (i+1))*mass m (i+1)^2 := by
  have hh := cassini m i
  have he : (-m.z)^i = m.z^i := by
    obtain ⟨j,rfl⟩ : ∃ j, i=j*2 := ⟨i/2,by omega⟩
    rw [Nat.mul_comm j,pow_mul,pow_mul,neg_sq]
  rw [hb,he,zero_mul,zero_sub] at hh
  rw [add_mul,one_mul,scale_mass m hb,pow_succ m.z i]
  linarith only [hh]

theorem monomer_sum (m : Model Z) (hb : m.boundary = 0) (hi : (i+1)%2=1) :
    (monomers m i + monomers m (i+2))*(1+scaleLoss m (i+1)) =
    2*monomers m (i+1) := by
  apply mul_right_cancel₀ (sq_pos_of_pos (mass_pos m (i+1))).ne'
  rw [mul_assoc (monomers m i + monomers m (i+2)),← odd_product m hb hi]
  have ht := monoMass_cassini m hb i
  rw [← monomers_mul m i,← monomers_mul m (i+2),← monomers_mul m (i+1)] at ht
  linarith only [ht]

theorem baseline_drop (m : Model Z) (hb : m.boundary = 0) (hi : (i+1)%2=1) :
    baseline m i - baseline m (i+1) = premium m (i+1) := by
  have ht := loss_nn m (i+1)
  rw [premium,eq_div_iff (by positivity)]
  have he : 2*(baseline m i-baseline m (i+1)) =
      2*monomers m (i+1) - (monomers m i+monomers m (i+2)) := by
    linarith only [baseline_diff m i,baseline_diff m (i+1)]
  linarith only [congrArg (· * (1+scaleLoss m (i+1))) he,monomer_sum m hb hi]

end Patterns.Weighted.AxisFlow
