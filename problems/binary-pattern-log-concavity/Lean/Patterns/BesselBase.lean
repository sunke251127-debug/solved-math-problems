import Patterns.TiltInfinite

/-! The discrete Bessel weights with parameter a > 0 (order a-1),
omitting a common normalization and a geometric factor. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

def bessel (a : ℝ) : Coeffs
  | 0 => 1
  | i+1 => bessel a i / (((i:ℝ)+1)*(a+i))

def quad (a x : ℝ) := x*(a+x-1)

variable {a : ℝ}

theorem bessel_pos (ha : 0 < a) (i : ℕ) : 0 < bessel a i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [bessel]
    positivity

theorem bessel_step (ha : 0 < a) (i : ℕ) :
    quad a (i+1) * bessel a (i+1) = bessel a i := by
  rw [bessel,quad,show a+(i+1:ℝ)-1=a+i by ring,mul_div_cancel₀ _ (by positivity)]

theorem bessel_right (ha : 0 < a) (i : ℕ) :
    rightRatio (bessel a) i = 1 / (((i:ℝ)+1)*(a+i)) := by
  have hi := bessel_pos ha i
  rw [rightRatio,bessel]
  field_simp

theorem bessel_left (ha : 0 < a) (i : ℕ) :
    leftRatio (bessel a) i = quad a i := by
  cases i with
  | zero => simp [leftRatio,prev,quad]
  | succ i =>
    rw [ratio_inverse,bessel_right ha,quad]
    push_cast
    field_simp
    ring

private theorem convex_inverse {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2*(1/((x+1)*(y+1))) ≤ 1/(x*y) + 1/((x+2)*(y+2)) := by
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem bessel_ref (ha : 0 < a) : InfiniteRef (bessel a) := by
  refine ⟨bessel_pos ha,?_,?_⟩
  · intro i
    have h := convex_inverse (by positivity : 0 < (i:ℝ)+1)
      (by positivity : 0 < a+(i:ℝ))
    simp only [Curved,bessel_right ha]
    push_cast
    change 2*(1/((i+1+1:ℝ)*(a+(i+1)))) ≤ 1/((i+1:ℝ)*(a+i))+
      1/((i+2+1:ℝ)*(a+(i+2)))
    rw [← add_assoc a (i:ℝ) 1,← add_assoc a (i:ℝ) 2,add_right_comm (i:ℝ) 2 1]
    exact h
  · intro i
    simp only [Curved,bessel_left ha,quad]
    push_cast
    linarith

def bweight (a t : ℝ) (i : ℕ) := bessel a i * t^i

theorem bweight_pos (ha : 0 < a) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    0 < bweight a t i := mul_pos (bessel_pos ha _) (pow_pos ht _)

theorem bweight_step (ha : 0 < a) (t : ℝ) (i : ℕ) :
    quad a (i+1) * bweight a t (i+1) = t*bweight a t i := by
  rw [bweight,bweight,← mul_assoc,bessel_step ha,pow_succ]
  ring

theorem bweight_one (a : ℝ) : bweight a 1 = bessel a := by
  funext i
  simp [bweight]

end Patterns.Relative
