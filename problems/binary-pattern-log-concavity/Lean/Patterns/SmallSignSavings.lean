import Patterns.SmallSignCorner

/-!
# How much remains after paying for each product

Keeping the same lower bound for every pair makes summation
over the whole interval possible. In the mixed terms, combine
the two orders before taking a lower bound.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign

variable {p t i j : ℤ} {s : ℕ} {l : ℝ}

theorem pure_margin {u v : ℝ} (hl : 1 ≤ l) (hu : 0 ≤ u)
    (hu' : u ≤ 2*l) (hv : 0 ≤ v) :
    l*(l+1)*(u*v)+u*(v+1) ≤ l*(l+1)*((u+1)*(v+1)) := by
  have he : u ≤ l*(l+1) := by nlinarith
  have hx := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ v+1 by linarith)
  have hl' : 0 ≤ l := by linarith
  linarith only [hx,mul_nonneg (show 0 ≤ l*(l+1) by positivity) hu]

theorem mixed_margin {u v : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 2*l) (hv : 0 ≤ v) :
    l*(u*v)+(l+1)*(u*(v-2))+2*u^2 ≤ 2*l*((u+1)*(v+1)) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ v+1 by linarith),
    mul_nonneg hu (show 0 ≤ 4*l+3-2*u by linarith)]

theorem pure (hl : 1 ≤ l) (hu : order s ≤ 2*l)
    (hp : 1 ≤ p) (ht : p < t) (hi : 1 ≤ i) (hi' : i ≤ p) (hj : 0 ≤ j) :
    l*(l+1)*(scale s t*(Y s t i*Z s t p j)) +
      order s*((t:ℝ)+1)*(X s t p*X s t (i+j)) ≤
        l*(l+1)*(scale s t*(X s t p*X s t (i+j))) := by
  have hl' : 0 ≤ l := by linarith
  have h := pure_margin hl (order_pos s).le hu
    (show 0 ≤ (t:ℝ) by exact_mod_cast (show 0 ≤ t by omega))
  have e := mul_le_mul_of_nonneg_right h
    (mul_nonneg (X_nonneg s t p) (X_nonneg s t (i+j)))
  have d := mul_le_mul_of_nonneg_left (both s hp ht hi hi' hj)
    (show 0 ≤ l*(l+1) by positivity)
  unfold scale at *
  linarith only [d,e]

theorem mixed (hl : 1 ≤ l) (hu : order s ≤ 2*l)
    (hp : 1 ≤ p) (ht : p < t) (hi : 1 ≤ i) (hi' : i ≤ p) :
    l*(scale s t*(Y s t i*Z s t p 0)) +
      (l+1)*(scale s t*(Y s t 0*Z s t p i)) +
        2*order s^2*(X s t p*X s t i) ≤ 2*l*(scale s t*(X s t p*X s t i)) := by
  have h := mixed_margin (order_pos s).le hu
    (show 0 ≤ (t:ℝ) by exact_mod_cast (show 0 ≤ t by omega))
  have e := mul_le_mul_of_nonneg_right h
    (mul_nonneg (X_nonneg s t p) (X_nonneg s t i))
  have d := mul_le_mul_of_nonneg_left (first s hp ht hi hi') (show 0 ≤ l by linarith)
  have d' := mul_le_mul_of_nonneg_left (second s hp ht hi) (show 0 ≤ l+1 by linarith)
  unfold scale at *
  linarith only [d,d',e]

end Patterns.Weighted.SmallSign
