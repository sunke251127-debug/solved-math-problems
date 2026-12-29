import Patterns.AxisFlowTailRelative

/-!
# Absorbing the relative error below cutoff 11991

For a small minimum score the room in the density
comparison covers the relative loss and the scale
factor together. The score of the center itself
can be arbitrarily large.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_reference (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (hh : 1000000000000000000 ≤ k) (hz : 0 < z)
    (ha : Density.Barrier.Region P K ∨ z ≤ Density.Peak.improved P) :
    reference P K z < (1-1/12000)*bulk P z*scale 1 k := by
  have hi : (Density.Barrier.level K:ℝ) ≤ 11991 := by
    exact_mod_cast (show Density.Barrier.level K ≤ 11991 by unfold Density.Barrier.level; omega)
  have hl : (1:ℝ)/11993 ≤ LocalAxis.room (Density.Barrier.level K) := by
    unfold LocalAxis.room
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hi])
  apply (Density.Barrier.margin hp hk hz ha).trans_le
  rw [mul_right_comm (1-1/12000)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hl,remote_scale hh]) (bulk_pos hp hz).le

theorem SaddlePoint.tail_strict (h : SaddlePoint c z x) (hr : h.range)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990) (hw : P ≤ c.p)
    (hh : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000)
    (ha : Density.Barrier.Region P K ∨ z ≤ Density.Peak.improved P)
    (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  have ht := (tail_reference hp hk hu hh h.weight ha).trans (h.tail_bulk hr hh hz hp hw)
  rwa [h.score_eq hi] at ht

end Patterns.Weighted.AxisFlow
