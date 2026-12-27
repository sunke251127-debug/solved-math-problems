import Patterns.AxisFlowProducts

/-!
# Converting both integer bounds to ordinary slopes

The middle row is a positive binomial. The two bounds use
the same rational number, with or without the fourth factor
in the remaining length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Recovery

variable {c : Center} {v q d : ℕ}

theorem speed_eq (h : Space.Strip c 0 v) :
    Space.speed c 1 0 0 =
      ((c.k:ℝ)+1)*Space.left c 0 v*ways (Recovery.total c+2) (room c v-2) /
        (ways (Recovery.total c) (room c v):ℝ)^2 := by
  rw [Space.speed,h.left.2,base_right h,base_middle h]

theorem speed_nn (h : Space.Strip c 0 v) : 0 ≤ Space.speed c 1 0 0 := by
  rw [speed_eq h]
  positivity

theorem speed_bound (h : Space.Strip c 0 v)
    (he : cost c.k (Space.left c 0 v) c.p (room c v)*q < d*Recovery.mass (Recovery.total c) (room c v)) :
    Space.speed c 1 0 0*(((c.k:ℝ)+3)*(c.p:ℝ)^2)*q < d := by
  have ht := clear_cost h.room he
  have hu : 0 < (ways (Recovery.total c) (room c v):ℝ) :=
    by exact_mod_cast ways_pos (Recovery.total c) (room c v)
  rw [speed_eq h,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact_mod_cast ht

theorem bounds (h : Space.Strip c 0 v) (hp : 8 ≤ c.p) :
    Space.speed c 1 0 0*(((c.k:ℝ)+3)*(c.p:ℝ)^2) < 4 ∧
    Space.speed c 1 0 0*(((c.k:ℝ)+3)*(c.p:ℝ)^2)*((room c v:ℝ)+3) < 48 := by
  obtain ⟨hs,ht⟩ := safe h hp
  constructor
  · simpa only [Nat.cast_one,Nat.cast_ofNat,mul_one] using
      (speed_bound (q:=1) (d:=4) h (by rw [mul_one]; exact hs))
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    (speed_bound (q:=room c v+3) (d:=48) h ht)

end Patterns.Weighted.AxisFlow
