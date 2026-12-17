import Patterns.DimerRegular
import Patterns.LongSupport

/-! Strict growth of adjacent score ratios even after division
by the effective length. This is a direct consequence of the positive
half-mass in the tilted order. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {X Y : Coeffs} {i j : ℕ}

theorem Slope.strict (hx : Slope X) (hi : 0 < X i) (hj : 0 < X j) (hij : i < j) :
    (j:ℝ)*X j*(unitPart ⊛ X) i < (i:ℝ)*X i*(unitPart ⊛ X) j := by
  have ht := hx i j hij.le
  have h : (i:ℝ) < j := by exact_mod_cast hij
  simp only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht
  linarith only [ht,mul_lt_mul_of_pos_right h (mul_pos hi hj)]

theorem Slope.ratio (hx : Slope X) (ho : Precedes (unitPart ⊛ X) Y)
    (hi : 0 < X i) (hj : 0 < X j) (hy : 0 < Y j)
    (hn : ∀ t, 0 ≤ X t) (hij : i < j) :
    (j:ℝ)*X j*Y i < (i:ℝ)*X i*Y j := by
  have hl := convolve_nn unit_kernel.nn hn
  apply lt_of_mul_lt_mul_left _ (hl j)
  linarith only [mul_lt_mul_of_pos_right (hx.strict hi hj hij) hy,
    mul_le_mul_of_nonneg_left (ho i j hij.le) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hj.le)]

theorem tiles_ratio (m : Model) (p c k : ℕ) (hp : 3 ≤ p)
    (hb : m.boundary=0 ∨ m.boundary=1) (hs : 1 ≤ c+k)
    (hi : 0 < tiles m p c k i) (hj : 0 < tiles m p c k j)
    (hy : 0 < tiles m p c (k+1) j) (hij : i < j) :
    (j:ℝ)*tiles m p c k j*tiles m p c (k+1) i <
      (i:ℝ)*tiles m p c k i*tiles m p c (k+1) j :=
  (regular m p hp hb c k hs).2.ratio
    (horizontal m (by omega) c (by rcases hb with h|h <;> simp [h]) k
      (fun t _ => all_ordered m p hp hb c t))
    hi hj hy (tiles_nn m p c k) hij

end Patterns.Weighted.Dimer
