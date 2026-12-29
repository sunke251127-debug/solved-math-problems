import Patterns.AxisFlowUlcMoment

/-!
# Retaining the forward length increments

On the rising half of the correction the displacement is exactly d − i.
Keep i of the d increments at the common starting mass. For the other
indices monotonicity of the ratio suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def wedgeCredit (d i : ℕ) : ℝ := if i ≤ d then (i:ℝ) else 0

theorem HitBase.pile_mono (h : HitBase f) (s : ℕ) : Monotone (hitPile f (s+1)) := by
  apply monotone_nat_of_le_succ
  intro t
  have he := pile_prior f s (t+1)
  rw [prior] at he
  linarith only [he,h.pile s (t+1)]

theorem HitBase.wedge_rate (h : HitBase f) (d s t i : ℕ) :
    let u := pileRatio f (s+4) t
    let v := 1-u
    ((s:ℝ)+2)*(pileRatio f (s+2) (d+t-i)-u) + wedgeCredit d i*v^2 ≤
      2*u*v + (d:ℝ)*v^2 := by
  dsimp only
  by_cases hi : i ≤ d
  · have he := h.peel_block s t (d-i)
    rw [show t+(d-i) = d+t-i by omega,Nat.cast_sub hi] at he
    rw [wedgeCredit,if_pos hi]
    linarith only [he]
  rw [wedgeCredit,if_neg hi]
  have hm := h.ratio_mono (s+2) (show d+t-i ≤ t by omega)
  have he := h.peel_block s t 0
  rw [add_zero,Nat.cast_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_left hm (show 0 ≤ (s:ℝ)+2 by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (1-pileRatio f (s+4) t))]

theorem HitBase.wedge_single (h : HitBase f) (d s t i : ℕ) :
    let u := pileRatio f (s+4) t
    let v := 1-u
    let Y := hitPile f (s+2)
    ((s:ℝ)+2)*(prior Y (d+t-i)-u*Y (d+t-i)) + wedgeCredit d i*v^2*Y t ≤
      (2*u*v+(d:ℝ)*v^2)*Y (d+t-i) := by
  dsimp only
  have he := mul_le_mul_of_nonneg_right (h.wedge_rate d s t i) (h.pile (s+2) (d+t-i)).le
  have hc : wedgeCredit d i*hitPile f (s+2) t ≤ wedgeCredit d i*hitPile f (s+2) (d+t-i) := by
    by_cases hi : i ≤ d
    · rw [wedgeCredit,if_pos hi]
      exact mul_le_mul_of_nonneg_left (h.pile_mono (s+1) (by omega)) (Nat.cast_nonneg i)
    simp [wedgeCredit,hi]
  rw [← h.ratio_mul]
  linarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg (1-pileRatio f (s+4) t))]

end Patterns.Weighted.AxisFlow
