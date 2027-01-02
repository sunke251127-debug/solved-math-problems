import Patterns.AxisFlowFarOffset

/-!
# A uniform bound for the secondary prefactor

The loss at the first odd index controls the
secondary prefactor for every possible actual
slot count. No parity is required of that count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_shift (hm : 0 ≤ M) (hr : M ≤ R+1) (he : 1 ≤ M*e)
    (hv : v-q ≤ 2*(M-2)*e) :
    R*Real.exp (-(2*(R-1)*e)) ≤ M*Real.exp (-v+q) := by
  have ha : 0 ≤ R-M+1 := by linarith only [hr]
  have hd : R ≤ M*Real.exp (2*(R-M+1)*e) := by
    linarith only [ha,mul_le_mul_of_nonneg_left he ha,mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (2*(R-M+1)*e)) hm]
  apply (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hv])) hm

theorem FarCandidate.prefactor (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    4*(slotsAt c:ℝ)*Real.exp (-(2*((slotsAt c:ℝ)-1)*Density.share c.p x z)) ≤
      farLoad P K z+8/25 := by
  let j := firstOddAtLeast K
  let v := farRate P K z
  let q := v/(8*(P:ℝ))
  have hp : (18:ℝ) ≤ P := by exact_mod_cast h.region.1
  have ht : 0 < z/(P:ℝ)^2 := by linarith only [h.region.2.2.1]
  have hj : (j:ℝ) ≤ (slotsAt c:ℝ)+1 := by
    exact_mod_cast (odd_le_succ K).trans (Nat.add_le_add_right (h.fits.2.trans (slot_range c).1) 1)
  obtain ⟨hv,he⟩ := h.offset hs
  have hd := far_shift (Nat.cast_nonneg j) hj he hv
  have ho : 4*Real.exp (-v) ≤ loss j (z/(P:ℝ)^2) :=
    Density.Barrier.odd_loss ht (firstOddAtLeast_odd K)
  have hh : 4*(j:ℝ)*Real.exp (-v) ≤ farLoad P K z := by
    change _ ≤ (j:ℝ)*loss j (z/(P:ℝ)^2)
    linarith only [mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg j)]
  have hx : (slotsAt c:ℝ)*Real.exp (-(2*((slotsAt c:ℝ)-1)*Density.share c.p x z)) ≤
      (j:ℝ)*Real.exp (-v+q) := hd
  rw [Real.exp_add] at hx
  apply le_trans _ (far_increase hp h.load_data.1 h.rate h.load_data.2.2)
  change _ ≤ farLoad P K z*Real.exp q
  linarith only [hx,mul_le_mul_of_nonneg_right hh (Real.exp_pos q).le]

end Patterns.Weighted.AxisFlow
