import Patterns.AxisFlowEdgeFourRow

/-!
# The shortest lengths at width four

The mixed-series bound gives a gap above one for every nonnegative activity,
including when one of the two neighbouring rows vanishes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset Conv Length

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

theorem quad_gap (hp : c.p=4) (hk : 10^160 ≤ c.k)
    (hz : 0 ≤ z) (hn : c.n ≤ 2*c.k+10^45) (hv : c.three) : 1 < c.gap z := by
  have h₀ : 2 ≤ c.p := by omega
  have hm := ((c.three_iff hz h₀).mp hv).2.1
  obtain ⟨hl,_,ha,hb⟩ := neighbors_degree c
  have hd : degreeAt c (c.k+1) ≤ c.n := by
    cases h₁ : c.base <;> cases h₂ : c.start <;>
      simp [Center.three,degreeAt,degreeShift,rowShift,h₁,h₂] at hv ⊢ <;> omega
  let j := c.n-degreeAt c (c.k+1)
  have hj : j ≤ 10^45 := by omega
  have hL := (quad_row hp hk hz (i:=c.k-1) le_rfl (by omega)
    (j:=j+4) (by omega) (by omega)).2
  have hM := (quad_row hp hk hz (i:=c.k) (by omega) (by omega)
    (j:=j+2) (by omega) (by omega)).1
  have hR := (quad_row hp hk hz (i:=c.k+1) (by omega) le_rfl
    (j:=j) (by omega) (by omega)).2
  have he : (0:ℝ) ≤ 1/10^60 := by norm_num
  have hB : 0 ≤ quadProfile c z (j+2) := mixed_nn (by positivity) (by positivity) _
  apply upgrade_score (le_trans (by norm_num : 10^45 ≤ (10:ℕ)^160) hk)
  exact short_combine (by norm_num) he (by norm_num) (c.row_nonneg _ hz) hm (c.row_nonneg _ hz)
    hB ((mul_le_of_le_one_left (c.row_nonneg _ hz) (sub_le_self _ he)).trans hL) hM
    ((mul_le_of_le_one_left (c.row_nonneg _ hz) (sub_le_self _ he)).trans hR)
    (mixed_minor (d:=10^45) (by positivity) (by positivity) (by norm_num) hj)

theorem edge_four_all (hp : c.p=4) (hk : 10^160 ≤ c.k)
    (hz : 0 ≤ z) (hn : c.n ≤ 2*c.k+10^45) : 1 < c.gap z := by
  by_cases h : c.three
  · exact quad_gap hp hk hz hn h
  have hr : c.row z (c.k+1) = 0 := le_antisymm
    (le_of_not_gt fun hh => h ((c.support_fixed hz (by omega) _).mp hh)) (c.row_nonneg _ hz)
  simp only [Center.gap,hr,mul_zero,zero_div,sub_zero,mul_one]
  have hv : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  linarith only [hv]

end Patterns.Weighted.AxisFlow
