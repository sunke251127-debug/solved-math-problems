import Patterns.RatioPair

/-!
# The rectangular product

Choose opposite ends in both coordinates. When the width t
is at most p+2 the squared product is bounded below by a power
with exponent twice the size of the rectangle.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {x y z t : ℝ} {p m : ℕ}

def block (y t : ℝ) : ℕ → ℝ
  | 0 => 1
  | p+1 => block y t p * step (y+p) t

theorem block_end (y t : ℝ) (p : ℕ) :
    block y t (p+1) = block y t p * step (y+p) t := rfl

theorem block_pos (hy : 0 < y) (ht : 0 ≤ t) (p : ℕ) : 0 < block y t p := by
  induction p with
  | zero => exact zero_lt_one
  | succ p ih => exact mul_pos ih (step_pos (by positivity) ht)

theorem block_start (y t : ℝ) (p : ℕ) :
    block y t (p+1) = step y t * block (y+1) t p := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [block_end y t (p+1),ih,block_end (y+1) t p,Nat.cast_succ,
      show y+((p:ℝ)+1) = y+1+p by ring,mul_assoc]

theorem vertical (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (p m : ℕ)
    (h : y+z+p+m ≤ 2*x+2) :
    (step x 1)^(2*m*p) ≤ block y m p * block z m p := by
  induction p generalizing y z with
  | zero => simp [block]
  | succ p ih =>
    rw [Nat.cast_succ] at h
    have hl := horizontal hx hy (show 0 < z+p by positivity) m (by linarith only [h])
    have hr := ih (show 0 < y+1 by positivity) hz (by linarith only [h])
    rw [Nat.mul_succ,pow_add,block_start y,block_end z]
    have he := step_pos hx zero_le_one
    exact (mul_le_mul hr hl (by positivity)
      (mul_nonneg (block_pos (by positivity) (Nat.cast_nonneg m) p).le
        (block_pos hz (Nat.cast_nonneg m) p).le)).trans_eq (by ring)

theorem rectangle (hy : 0 < y) (hm : m ≤ p+2) :
    (step (y+p) 1)^(m*p) ≤ block y m p := by
  have he : (m:ℝ) ≤ p+2 := by exact_mod_cast hm
  have hh := vertical (show 0 < y+p by positivity) hy hy p m (by linarith only [he])
  rw [show 2*m*p = m*p*2 by ring,pow_mul,← sq] at hh
  exact le_of_sq_le_sq hh (block_pos hy (Nat.cast_nonneg m) p).le

end Patterns.Weighted.Ratio
