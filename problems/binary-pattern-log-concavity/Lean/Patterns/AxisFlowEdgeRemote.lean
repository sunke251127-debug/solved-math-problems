import Patterns.AxisFlowEdgeRule
import Patterns.AxisFlowRemoteRange

/-!
# The same support bound for a quadratic weight

At widths at least 18 the displacement provides
sixteen powers of the length deficit. This absorbs
a weight as large as four times the squared score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem edge_quadratic (hp : 18 ≤ c.p) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 4*(c.k:ℝ)^2) (hn : c.n ≤ 2*c.k+10000000000000) :
    1 < c.gap z := by
  have hh : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  apply edge_rule (by omega : 4 ≤ c.p) (by decide : 3 ≤ 10000000000000) hz
    (w:=10000000000000) (j:=15) (by norm_num) (by linarith only [hh]) (by omega) _ hn
  have hs := pow_le_pow_left₀ (by norm_num) hh 13
  have hq : 1 ≤ (c.k:ℝ)^2 := one_le_pow₀ (by linarith only [hh])
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (c.k:ℝ))
  rw [← pow_add] at hm
  norm_num at hm ⊢
  linarith only [hm,hq,ht]

theorem remote_quadratic (hu : P ≤ 54) (hk : 1000000000000000000 ≤ K)
    (hs : K ≤ k) (hr : remoteRegion P K z) :
    z ≤ 4*(k:ℝ)^2 := by
  have hp : 18 ≤ P := hr.1
  have ht : (P:ℝ) ≤ 54 := by exact_mod_cast hu
  have hh : (10:ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
  have hj : (firstOddAtLeast K:ℝ) ≤ (k:ℝ)+1 := by
    exact_mod_cast (odd_le_succ K).trans (Nat.add_le_add_right hs 1)
  have hl : (firstOddAtLeast K:ℝ) ≤ 11/10*k := by linarith only [hh,hj]
  have hm : 1600*(z/(P:ℝ)^2) < (firstOddAtLeast K:ℝ)^2 := hr.2.2.2.2
  have hP : 0 < P := by omega
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hm
  have hv := mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2)
    (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _) (sq_nonneg _)
  linarith only [hm,hv,sq_nonneg (k:ℝ)]

end Patterns.Weighted.AxisFlow
