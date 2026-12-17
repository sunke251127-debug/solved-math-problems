import Patterns.DimerWords

/-! The available-length estimate pays for a falling factorial
in place of the length power. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {X Y : Coeffs} {i j h : ℕ}

private theorem buffer (s a b x y u v : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hab : a < b)
    (hx : 0 < x) (hy : 0 < y) (hv : 0 ≤ v)
    (hb : s*v ≤ (b-s)*y) (ht : b*y*(1/2*x+u) ≤ a*x*(1/2*y+v)) :
    (2*b-s)*y*u < (2*a-s)*x*v := by
  have hb' : s ≤ b :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left ((mul_nonneg hs.le hv).trans hb) hy)
  apply lt_of_mul_lt_mul_left _ (ha.trans hab.le)
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*b-s by linarith),
    mul_le_mul_of_nonneg_left hb (mul_pos (sub_pos.mpr hab) hx).le,
    mul_pos (mul_pos (sub_pos.mpr hab) hs) (mul_pos hx hy)]

theorem Free.falling (hf : Free h X) (hs : 1 ≤ h) (hx : Slope X)
    (hi : 0 < X i) (hj : 0 < X j) (hij : i < j) :
    (2*(j:ℝ)-h)*X j*(unitPart ⊛ X) i < (2*(i:ℝ)-h)*X i*(unitPart ⊛ X) j := by
  have ht := hx i j hij.le
  simp only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht
  exact buffer _ _ _ _ _ _ _ (by exact_mod_cast hs : (0:ℝ) < h) (Nat.cast_nonneg _)
    (by exact_mod_cast hij) hi hj (convolve_nn unit_kernel.nn hf.nn j)
    ((div_le_iff₀ hj).mp (hf.upper hj)) ht

theorem Free.min_length (hf : Free h X) (hi : 0 < X i) : (h:ℝ) ≤ i :=
  sub_nonneg.mp ((div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (convolve_nn unit_kernel.nn hf.nn i)) hi.le).trans (hf.upper hi))

theorem Free.falling_ratio (hf : Free h X) (hs : 1 ≤ h) (hx : Slope X)
    (ho : Precedes (unitPart ⊛ X) Y)
    (hi : 0 < X i) (hj : 0 < X j) (hy : 0 < Y j) (hij : i < j) :
    (2*(j:ℝ)-h)*X j*Y i < (2*(i:ℝ)-h)*X i*Y j := by
  have hl := convolve_nn unit_kernel.nn hf.nn
  have ht : 0 ≤ 2*(j:ℝ)-h := by linarith [hf.min_length hj,Nat.cast_nonneg (α:=ℝ) j]
  apply lt_of_mul_lt_mul_left _ (hl j)
  linarith only [mul_lt_mul_of_pos_right (hf.falling hs hx hi hj hij) hy,
    mul_le_mul_of_nonneg_left (ho i j hij.le) (mul_nonneg ht hj.le)]

theorem tiles_falling (m : Model) (p c k : ℕ) (hp : 3 ≤ p)
    (hb : m.boundary=0 ∨ m.boundary=1) (hs : 1 ≤ c+k)
    (hi : 0 < tiles m p c k i) (hj : 0 < tiles m p c k j)
    (hy : 0 < tiles m p c (k+1) j) (hij : i < j) :
    (2*(j:ℝ)-(↑(c+k):ℝ))*tiles m p c k j*tiles m p c (k+1) i <
      (2*(i:ℝ)-(↑(c+k):ℝ))*tiles m p c k i*tiles m p c (k+1) j :=
  (tiles_free m p c k).falling_ratio hs (regular m p hp hb c k hs).2
    (horizontal m (by omega) c (by rcases hb with h|h <;> simp [h]) k
      (fun t _ => all_ordered m p hp hb c t))
    hi hj hy hij

end Patterns.Weighted.Dimer
