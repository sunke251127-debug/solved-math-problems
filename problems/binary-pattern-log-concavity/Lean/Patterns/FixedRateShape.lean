import Patterns.FixedRatePower
import Patterns.RatioChoose

/-!
# One real parameter for the full-degree bound

The parameter is r=1+t/x, where t is the middle degree plus one
and x is the shifted right slack. Both strict inequalities work
at finite lengths, before optimizing over the parameter.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Ratio

variable {p s : ℕ} {y r t : ℝ}

def shape (p : ℕ) (r : ℝ) := 4*(r-1)^2 / spread (r^p)

theorem pow_gt (hr : 1 < r) (hp : 1 ≤ p) : 1 < r^p := by
  obtain ⟨n,rfl⟩ : ∃ n, p = n+1 := ⟨p-1,by omega⟩
  rw [pow_succ]
  exact hr.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hr).le (one_le_pow₀ hr.le))

theorem shape_pos (hr : 1 < r) (hp : 1 ≤ p) : 0 < shape p r :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hr)))
    (spread_pos (pow_gt hr hp))

theorem shape_lt (hr : 1 < r) (hp : 2 ≤ p) :
    shape p r < 4/((p:ℝ)-1)^2 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  rw [shape,div_lt_div_iff₀ (spread_pos (pow_gt hr (by omega : 1 ≤ p)))
    (sq_pos_of_pos (sub_pos.mpr h))]
  linarith only [power_lower hr hp]

theorem shape_decreases (hr : 1 < r) (hp : 1 ≤ p) :
    shape (p+1) r < shape p r := by
  have a := spread_pos (pow_gt hr hp)
  have b := reserve hr p
  have c : spread (r^p) < spread (r^(p+1)) :=
    lt_trans (lt_mul_of_one_lt_left a hr) b
  exact div_lt_div_of_pos_left (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hr))) a c

theorem shape_bound (hy : 0 < y) (ht : 0 < t) (hp : 1 ≤ p) :
    4*t/((y+p)*(y+p+1)*spread (block y t p)) < shape p (step (y+p) t)/t := by
  let x := y+(p:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hs := one_lt_step hx ht
  have hl := spread_pos (pow_gt hs hp)
  have hb : spread (step x t ^ p) ≤ spread (block y t p) :=
    spread_mono (one_le_pow₀ hs.le) (block_lower hy ht.le le_rfl)
  calc
    _ < 4*t/(x*x*spread (step x t ^ p)) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      exact (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (show x < x+1 by linarith) hx) hl).trans_le
          (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = shape p (step x t)/t := by
      rw [shape,show step x t-1=t/x by rw [step]; field_simp <;> ring]
      field_simp

theorem shifted (d : ℕ) (hp : 1 ≤ p) (hs : 1 ≤ s) :
    A p s (d+p+1) <
      shape p (step ((d:ℝ)+1+p) s)/s := by
  rw [formula]
  exact shape_bound (by positivity) (by positivity) hp

end Patterns.Weighted.FixedRate
