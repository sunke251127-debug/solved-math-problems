import Patterns.RatioPower

/-!
# A uniform bound for the spread of a rectangular product

Pair both indices up to any m ≤ min(t,p+2), then use the secant
inequality to extend from m to t. The inequality is strict for
p*m ≥ 2 even if m=p+2.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {y t : ℝ} {m p : ℕ}

theorem start (hy : 0 < y) (hm : m ≤ p+2) (h : 2 ≤ m*p) :
    ((m:ℝ)*p)^2 / ((y+p)*(y+p+1)) < spread (block y m p) := by
  have hx : 0 < y+p := by positivity
  have hl := one_lt_step hx zero_lt_one
  have hh := (powers hl h).trans_le
    (spread_mono (one_le_pow₀ hl.le) (rectangle hy hm))
  rw [unit_spread hx,Nat.cast_mul,mul_one_div] at hh
  exact hh

theorem lower (hy : 0 < y) (hm : m ≤ p+2) (h : 2 ≤ m*p) (ht : (m:ℝ) ≤ t) :
    t*m*(p:ℝ)^2 < (y+p)*(y+p+1) * spread (block y t p) := by
  have h₁ : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  have h₂ : 0 < (m:ℝ) := by exact_mod_cast h₁
  have h₃ := h₂.trans_le ht
  have h₄ := div_lt_div_of_pos_right (start hy hm h) h₂
  have he := h₄.trans_le (secant hy h₂ ht p)
  rw [div_lt_div_iff₀ h₂ h₃] at he
  have hx : 0 < (y+p)*(y+p+1) := by positivity
  rw [div_mul_eq_mul_div,div_lt_iff₀ hx] at he
  apply lt_of_mul_lt_mul_left _ h₂.le
  linarith only [he]

theorem block_gt (hy : 0 < y) (ht : 0 < t) (hp : 1 ≤ p) : 1 < block y t p := by
  have one (i : ℕ) : 1 ≤ block y t i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact one_le_mul_of_one_le_of_one_le ih (one_lt_step (by positivity) ht).le
  obtain _|i := p
  · omega
  exact (one_lt_step (by positivity : 0 < y+i) ht).trans_le
    (le_mul_of_one_le_left (step_pos (by positivity) ht.le).le (one i))

theorem kernel (hy : 0 < y) (hm : m ≤ p+2) (h : 2 ≤ m*p) (ht : (m:ℝ) ≤ t) :
    4*t / ((y+p)*(y+p+1)*spread (block y t p)) < 4/((m:ℝ)*p^2) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  have hl : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  have h₁ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h₂ := spread_pos (block_gt hy h₁ hp)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [lower hy hm h ht]

end Patterns.Weighted.Ratio
