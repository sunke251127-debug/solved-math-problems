import Patterns.JointRate
import Patterns.AxisFailure
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Algebraicity of the first-order obstruction

Read off the numerator of the first divided difference at u = 0.
Its positive zeros are exactly the positive critical weights. Strict
monotonicity excludes the zero polynomial, even when no root exists.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Polynomial Low

variable {P j : ℕ} {z : ℝ}

def descending (P j : ℕ) (hp : 1 ≤ P) (hj : 1 ≤ j) : Center :=
  ⟨true,true,P,0,1,j,hp,le_rfl,hj⟩

def criticalPolynomial (P j : ℕ) (hp : 1 ≤ P) (hj : 1 ≤ j) : ℚ[X] :=
  (quotient (descending P j hp hj)).step.top.coeff 0

theorem critical_zero (hp : 1 ≤ P) (hj : 1 ≤ j) (ho : j%2 = 1) (hz : 0 < z) :
    aeval z (criticalPolynomial P j hp hj) = 0 ↔ firstCoeff P j z = 0 := by
  let c := descending P j hp hj
  let w := c.atWeight z hz.le
  let q := (quotient c).step
  have h : q.val z 0 = ((j:ℝ)+1-oddGap j (z/(P:ℝ)^2))*firstCoeff P j z := by
    have hv : q.val z 0 = ((j:ℝ)+1-column w.model (w.correction false) j)*Eventual.bend w j :=
      first_value c hz
    rw [limit_eq w rfl rfl (P:=P) rfl (z:=z) rfl ho,
      bend_eq w rfl rfl (P:=P) rfl (z:=z) rfl ho] at hv
    exact hv
  have hm := sub_pos.mpr (odd_lt_factor j (show 0 ≤ z/(P:ℝ)^2 by positivity))
  have hn : atPair z 0 q.bot ≠ 0 := (quotient c).step_nonzero (quotient_origin c hz.le)
  change aeval z (q.top.coeff 0) = 0 ↔ _
  have hq : q.val z 0 = 0 ↔ atPair z 0 q.top = 0 := by
    rw [Fraction.val,div_eq_zero_iff,or_iff_left hn]
  rw [← pair_zero,← hq,h,mul_eq_zero,or_iff_right hm.ne']

theorem critical_nonzero (hp : 1 ≤ P) (hj : 1 ≤ j) (ho : j%2 = 1) :
    criticalPolynomial P j hp hj ≠ 0 := by
  intro h
  have hv (t : ℝ) (ht : 0 < t) := (critical_zero hp hj ho ht).mp (by rw [h,map_zero])
  have hl := coeff_strict hp hj (show (1:ℝ) ∈ Set.Ici 0 by norm_num [Set.mem_Ici])
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num [Set.mem_Ici]) (by norm_num)
  rw [hv _ (by norm_num),hv _ (by norm_num)] at hl
  exact lt_irrefl _ hl

theorem algebraic (hp : 1 ≤ P) (ho : j%2 = 1) (hz : 0 < z)
    (he : firstCoeff P j z = 0) : IsAlgebraic ℚ z := by
  have hj : 1 ≤ j := by omega
  exact ⟨criticalPolynomial P j hp hj,critical_nonzero hp hj ho,
    (critical_zero hp hj ho hz).mpr he⟩

end Patterns.Weighted.Joint
