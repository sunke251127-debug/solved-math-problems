import Patterns.AxisFlowEdgeLossTwo

/-!
# Comparing three rows at width four to one mixed series

The margin of three times the length allowance covers both neighbour shifts.
At the chosen score threshold the relative error of each rate is at most
10^(-110), and the accumulated error of a row is at most 10^(-60).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset Conv Length

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

def quadProfile (c : Center) (z : ℝ) :=
  edgeMixed (z*(↑(c.k+3*10^45:ℕ):ℝ)) (↑(2*(c.k+3*10^45):ℕ))

theorem quad_rate (hk : 10^160 ≤ c.k) :
    (1-1/10^110)*(↑(c.k+3*10^45:ℕ):ℝ) ≤ (↑(c.k-3*10^45:ℕ):ℝ) := by
  have hh : (10:ℝ)^160 ≤ c.k := by exact_mod_cast hk
  have hu : 3*10^45 ≤ c.k := le_trans (by norm_num) hk
  rw [Nat.cast_sub hu]
  push_cast
  linarith only [hh]

theorem quad_row (hp : c.p=4) (hk : 10^160 ≤ c.k) (hz : 0 ≤ z)
    (hi : c.k-1 ≤ i) (hu : i ≤ c.k+1) (hn : c.n=degreeAt c i+j) (hj : j ≤ 10^45+4) :
    (1-1/10^60)*quadProfile c z j ≤ c.row z i ∧ c.row z i ≤ quadProfile c z j := by
  have ht : (j:ℝ) ≤ 10^45+4 := by exact_mod_cast hj
  have he := quad_rate hk
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  unfold degreeAt at hn
  rw [← literal c hz i ((i+rowShift c)/2) le_rfl,hp,show offset c=boundary c from rfl]
  have hh := quad_series (u:=c.k-3*10^45) (v:=c.k+3*10^45)
    (Space.boundary_le c) hn hz (by omega) (by omega) (by omega) (by omega)
  refine ⟨le_trans ?_ hh.1,hh.2⟩
  unfold quadProfile
  apply mixed_loss (E:=1/10^110) (by positivity) (by positivity) (by norm_num) (by norm_num)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he hz
  · rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  linarith only [ht]

end Patterns.Weighted.AxisFlow
