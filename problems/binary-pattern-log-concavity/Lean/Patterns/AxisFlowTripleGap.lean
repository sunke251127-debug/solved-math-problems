import Patterns.AxisFlowTripleRow
import Patterns.AxisFlowEdgeGap

/-!
# Strict comparison at width three near the support

The gap estimate is uniform in the activity. Match
the three excesses to exponents j+4, j+2 and j.
The common rate drops out of the minor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem triple_gap (hp : c.p=3) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (hn : c.n ≤ 2*c.k+100000) (hv : c.three) : 1 < c.gap z := by
  have h₀ : 2 ≤ c.p := by omega
  have hm := ((c.three_iff hz h₀).mp hv).2.1
  obtain ⟨hl,_,ha,hb⟩ := neighbors_degree c
  have hd : degreeAt c (c.k+1) ≤ c.n := by
    cases h₁ : c.base <;> cases h₂ : c.start <;>
      simp [Center.three,degreeAt,degreeShift,rowShift,h₁,h₂] at hv ⊢ <;> omega
  let j := c.n-degreeAt c (c.k+1)
  have hj : j ≤ 100000 := by omega
  have hL := (triple_row hp hk hz (i:=c.k-1) le_rfl (by omega)
    (j:=j+4) (by omega) (by omega)).2
  have hM := (triple_row hp hk hz (i:=c.k) (by omega) (by omega)
    (j:=j+2) (by omega) (by omega)).1
  have hR := (triple_row hp hk hz (i:=c.k+1) (by omega) le_rfl
    (j:=j) (by omega) (by omega)).2
  have he : (0:ℝ) ≤ 1/4000000 := by norm_num
  have hy : 0 ≤ tripleRate c z := by unfold tripleRate; positivity
  have hB : 0 ≤ poissonTerm (tripleRate c z) (j+2) := by unfold poissonTerm; positivity
  apply upgrade_score (by omega : 100000 ≤ c.k)
  exact short_combine (by norm_num) he (by norm_num) (c.row_nonneg _ hz) hm (c.row_nonneg _ hz)
    hB (factorial_upper he hL (c.row_nonneg _ hz)) hM (factorial_upper he hR (c.row_nonneg _ hz))
    (poisson_minor (d:=100000) _ (by decide) hj)

theorem edge_three (hp : c.p=3) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (hn : c.n ≤ 2*c.k+100000) : 1 < c.gap z := by
  by_cases h : c.three
  · exact triple_gap hp hk hz hn h
  have hr : c.row z (c.k+1) = 0 := le_antisymm
    (le_of_not_gt fun hh => h ((c.support_fixed hz (by omega) _).mp hh)) (c.row_nonneg _ hz)
  simp only [Center.gap,hr,mul_zero,zero_div,sub_zero,mul_one]
  have hv : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  linarith only [hv]

end Patterns.Weighted.AxisFlow
