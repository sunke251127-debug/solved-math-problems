import Patterns.LongPatternBinomial

/-!
# Two products at opposite ends of an interval

Each pair of denominators has average at most x. Pair the
first and last unit steps, then remove both. This yields the
product inequality by induction without logarithms.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {x y z t : ℝ}

def step (y t : ℝ) := (y+t)/y

theorem step_pos (hy : 0 < y) (ht : 0 ≤ t) : 0 < step y t :=
  div_pos (by positivity) hy

theorem one_lt_step (hy : 0 < y) (ht : 0 < t) : 1 < step y t := by
  rw [step,lt_div_iff₀ hy,one_mul]
  exact lt_add_of_pos_right _ ht

theorem step_add (hy : 0 < y) (ht : 0 ≤ t) (u : ℝ) :
    step y (t+u) = step y t * step (y+t) u := by
  have h := hy.trans_le (le_add_of_nonneg_right ht)
  unfold step
  field_simp <;> ring

theorem pair (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : y+z ≤ 2*x) :
    (step x 1)^2 ≤ step y 1 * step z 1 := by
  have ha : 2*(y*z) ≤ x*(y+z) := by
    linarith only [sq_nonneg (y-z),mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ y+z)]
  rw [step,step,step,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*x+1),
    mul_le_mul_of_nonneg_left h hx.le]

theorem horizontal (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (m : ℕ)
    (h : y+z+m ≤ 2*x+1) :
    (step x 1)^(2*m) ≤ step y m * step z m := by
  induction m generalizing y z with
  | zero => simp [step,div_self hy.ne',div_self hz.ne']
  | succ m ih =>
    rw [Nat.cast_succ] at h ⊢
    have hl := pair hx hy (show 0 < z+m by positivity) (by linarith only [h])
    have hr := ih (show 0 < y+1 by positivity) hz (by linarith only [h])
    rw [Nat.mul_succ,pow_add,step_add hz (Nat.cast_nonneg m),
      show (m:ℝ)+1 = 1+m by ring,step_add hy zero_le_one]
    have he := step_pos hx zero_le_one
    exact (mul_le_mul hr hl (by positivity)
      (mul_nonneg (step_pos (by positivity) (Nat.cast_nonneg m)).le
        (step_pos hz (Nat.cast_nonneg m)).le)).trans_eq (by ring)

end Patterns.Weighted.Ratio
