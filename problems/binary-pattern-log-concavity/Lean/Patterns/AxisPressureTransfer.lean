import Patterns.AxisPressureLimit

/-!
# Use the maximizing score at a second radius

Move the same positive term between two tilts. The word
count then cancels. Each limit point of the score per unit
length maximizes a smooth scalar function of the radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Filter Topology

variable {Z : ℝ} (m : Model Z) {p n k : ℕ} {x y : ℝ}

def objective (p : ℕ) (z a x : ℝ) := Real.log x - a * pressure p z x

theorem term_eq (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z)
    (hn : 1 ≤ n) (hc : 0 < mainRow m p n k) :
    Real.log (term m p (price p m.z x) n k * x^n) / n =
      Real.log (mainRow m p n k) / n + objective p m.z ((k:ℝ)/n) x := by
  have ht := price_pos hp hx h hz
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [term,Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' (by positivity),
    Real.log_pow,Real.log_pow,price,Real.log_inv,objective,pressure]
  field_simp
  <;> ring

theorem transfer (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z)
    (hy : 0 < y) (hy' : y < 1) (hn : 1 ≤ n) :
    height m p x n + objective p m.z (score m p x n) y ≤
      height m p y n + objective p m.z (score m p x n) x := by
  let k := mode m p (price p m.z x) n
  have hc : 0 < mainRow m p n k := mode_pos m p n (price_pos hp hx h hz)
  have ht := price_pos hp hy hy' hz
  have hd : 0 < term m p (price p m.z y) n k * y^n := by
    unfold term
    positivity
  have he := div_le_div_of_nonneg_right (Real.log_le_log hd
    (mul_le_mul_of_nonneg_right (term_le m p (price p m.z y) n k) (pow_nonneg hy.le n)))
      (Nat.cast_nonneg (α:=ℝ) n)
  rw [term_eq m hp hy hy' hz hn hc] at he
  change Real.log (term m p (price p m.z x) n k * x^n) / n +
    objective p m.z ((k:ℝ)/n) y ≤
    Real.log (peak m p (price p m.z y) n * y^n) / n + objective p m.z ((k:ℝ)/n) x
  rw [term_eq m hp hx h hz hn hc,add_right_comm]
  exact add_le_add he le_rfl

end Patterns.Weighted.AxisPressure
