import Patterns.AxisFlowEdgeLoss
import Patterns.AxisFlowTripleSeries

/-!
# Three-letter tiles with at most 100004 units of excess

The same two rates work for the center and its neighbors.
The lower rate reserves 300000 sites. The relative reduction
is at most one part in a trillion before taking powers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

def tripleRate (c : Center) (z : ℝ) := (z+2)*(↑(c.k+300000:ℕ):ℝ)

theorem triple_rate (hk : 1000000000000000000 ≤ c.k) (hz : 0 ≤ z) :
    (1-1/1000000000000)*tripleRate c z ≤ (z+2)*(↑(c.k-300000:ℕ):ℝ) := by
  rw [tripleRate,mul_left_comm,Nat.cast_add,Nat.cast_sub (by omega : 300000 ≤ c.k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  norm_num
  linarith only [hh]

theorem triple_row (hp : c.p=3) (hk : 1000000000000000000 ≤ c.k) (hz : 0 ≤ z)
    (hi : c.k-1 ≤ i) (hu : i ≤ c.k+1) (hn : c.n=degreeAt c i+j) (hj : j ≤ 100004) :
    (1-1/4000000)*poissonTerm (tripleRate c z) j ≤ c.row z i ∧
      c.row z i ≤ poissonTerm (tripleRate c z) j := by
  have ht : (j:ℝ) ≤ 100004 := by exact_mod_cast hj
  have he := triple_rate hk hz
  have hh : 0 ≤ tripleRate c z := by unfold tripleRate; positivity
  apply factorial_bounds (j:=j) (L:=1/4000000) (R:=c.row z i) hh (by norm_num : (1:ℝ)/1000000000000 ≤ 1)
    (by linarith only [ht]) he
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  unfold degreeAt at hn
  rw [← literal c hz i ((i+rowShift c)/2) le_rfl,hp,show offset c=boundary c from rfl]
  unfold tripleRate
  exact triple_series (Space.boundary_le c) hn hz (by omega) (by omega) (by omega) (by omega)

end Patterns.Weighted.AxisFlow
