import Patterns.AxisFlowTailProfile

/-!
# An arithmetic test for a bounded cap

An explicit inequality in the two integer parameters
puts the entire first-order cap in the range of the
uniform bounded-activity theorem.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

def smallCap (P j : ℕ) : Prop :=
  P < j ∧ (j+2)^3*P^2 ≤ 4748760*(j-P)

theorem smallCap.bound (h : smallCap P j) (hp : 1 ≤ P) (hz : 0 ≤ z)
    (hf : 0 ≤ firstCoeff P j z) : z ≤ 1187190.2024 := by
  obtain ⟨hj,hh⟩ := h
  have hi : (P:ℝ) < j := by exact_mod_cast hj
  have hd : 0 < (j:ℝ)-P := sub_pos.mpr hi
  have he : ((j:ℝ)+2)^3*(P:ℝ)^2 ≤ 4748760*((j:ℝ)-P) := by
    have ha : ((j:ℝ)+2)^3*(P:ℝ)^2 ≤ 4748760*(↑(j-P:ℕ):ℝ) := by exact_mod_cast hh
    rwa [Nat.cast_sub hj.le] at ha
  have ht : (j:ℝ)-P ≤ ((j:ℝ)+2)^3*coord P z := by
    have hn := hf.trans (tail_profile P (by omega : 1 ≤ j) (coord_mem hp hz))
    linarith only [hn]
  rw [coord,← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,ht,hd,mul_nonneg hd.le (sq_nonneg (P:ℝ))]

theorem smallCap.window (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (h : smallCap P (firstOddAtLeast K)) (hJ : 1000000000000000000 ≤ J+1) :
    valid P K = LongPattern.window P K J := by
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine Set.Subset.antisymm (LongPattern.valid_subset hp hk hj) ?_
  intro z hz
  have ha := LongPattern.window_cap hp hk hj hz
  exact (tail_window hp hk hu hJ hz.1 (h.bound hp hz.1 ha.2)).mpr hz

end Patterns.Weighted.AxisFlow
