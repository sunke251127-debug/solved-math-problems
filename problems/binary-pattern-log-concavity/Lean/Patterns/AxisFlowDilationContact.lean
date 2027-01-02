import Patterns.AxisFlowDilationLaws

/-!
# What a minimizing length implies for the count ratios

For each adjacent length the two shifted ratios have
product at most the square of the central ratio. The
same conclusion holds at any other supported length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem ratio_minor {s : LocalAxis.Side} (h : Point P K s z c)
    (hn : c.n ≤ n+1) :
    lengthRatio c n (c.k-1) z * lengthRatio c n (c.k+1) z ≤ lengthRatio c n c.k z ^ 2 := by
  obtain ⟨ha,he⟩ := h.adjacent hn
  obtain ⟨hl,hb,hr⟩ := h.rows
  rw [Center.gap,trial] at he
  have ht := le_of_mul_le_mul_left he (show 0 < (c.k:ℝ)+1 by positivity)
  have hm : counts c z n (c.k-1)*counts c z n (c.k+1)/counts c z n c.k^2 ≤
      c.row z (c.k-1)*c.row z (c.k+1)/c.row z c.k^2 := by
    linarith only [ht]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hm
  unfold lengthRatio
  rw [div_mul_div_comm,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact hm.trans_eq (mul_comm _ _)

theorem scaled_minor {a b u v q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : u*v ≤ q^2) :
    (a*u+b*v+q*(a+b))*(a*u+b*v-q*(a+b)) ≤
      (a*u-b*v)^2-q^2*(a-b)^2 := by
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)]

def factorAt (k : ℕ) (f q : ℕ → ℝ) :=
  f (k-1)*q (k-1)+f (k+1)*q (k+1)+q k*(f (k-1)+f (k+1))

def spanAt (k : ℕ) (f : ℕ → ℝ) := f (k-1)-f (k+1)

def bendAt (k : ℕ) (f : ℕ → ℝ) := f (k-1)+f (k+1)-2*f k

def meanSpan (c : Center) (z : ℝ) :=
  mean c (c.k-1) z - mean c (c.k+1) z

end Patterns.Weighted.AxisFlow
