import Patterns.AxisFlowHighModel

/-!
# Charging the corrected loss to the first coefficient

The change in the activity is controlled by the
mean number of monomers. The first coefficient
bounds the resulting premium for the actual row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highMargin (m : Model Z) (p n r s : ℕ) :=
  highBase m r/(n:ℝ)*(1+19/50*loadFactor p n s)

theorem HighRow.loss_shift (h : HighRow m p n r s) :
    1+loss r (m.z/highWidth p n s^2) ≤
      (1+scaleLoss m r)*(1+premium (bare m) r*((s:ℝ)/n)*(1+19/50*loadFactor p n s)) := by
  have hw : (bare m).p ≤ highWidth p n s*Real.exp (highTilt (highDebit p n s)) :=
    h.width_eq.trans_le h.toHighRange.cover
  have ht := high_loss (bare m) rfl h.toHighRange.effective hw r
  have hm : 0 ≤ monomers (bare m) r :=
    div_nonneg (monoMass_nonneg (bare m) rfl _) (mass_pos (bare m) _).le
  have he := h.toHighRange.increment hm h.mean
  have hl := loss_nn (bare m) r
  have hv : (1+scaleLoss (bare m) r)*premium (bare m) r =
      monomers (bare m) r*scaleLoss (bare m) r :=
    mul_div_cancel₀ _ (by positivity : 1+scaleLoss (bare m) r ≠ 0)
  change 1+loss r ((bare m).z/highWidth p n s^2) ≤
    (1+scaleLoss (bare m) r)*(1+premium (bare m) r*((s:ℝ)/n)*(1+19/50*loadFactor p n s))
  have hh := congrArg (fun y => y*((s:ℝ)/n)*(1+19/50*loadFactor p n s)) hv
  linarith only [ht,mul_le_mul_of_nonneg_left he hl,hh]

theorem HighRow.loss_paid (h : HighRow m p n r s) :
    1+loss r (m.z/highWidth p n s^2) ≤
      (1+loss r (m.z/(p:ℝ)^2))*(1+highMargin m p n r s) := by
  have ht := h.loss_shift
  rw [scaleLoss,h.width_eq] at ht
  apply ht.trans
  have hl : 0 ≤ loss r (m.z/(p:ℝ)^2) := by have := m.hz; unfold loss; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hh := h.toHighRange.load.1
  unfold highMargin
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc,mul_comm (premium (bare m) r)]
  exact div_le_div_of_nonneg_right h.budget_base (Nat.cast_nonneg n)

end Patterns.Weighted.AxisFlow
