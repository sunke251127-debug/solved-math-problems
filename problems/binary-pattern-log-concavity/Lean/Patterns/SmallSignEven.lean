import Patterns.SmallSignBand

/-!
# The penultimate determinant for an even row with a boundary term

This is inequality (10) of small-pattern-sign for ε=1, after
coefficient extraction. It applies to every positive p. In particular,
no upper bound on the length of the pattern is needed.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Finset

variable {p t : ℤ} {s : ℕ} {l : ℝ}

theorem pay (s : ℕ) (hp : 1 ≤ p) (ht : p < t) :
    scale s t * (Y s t 0*Z s t p 0) ≤
      order s*((t:ℝ)+1)*(X s t p*grid s t p) +
        2*order s^2*(X s t p*line s t p) := by
  have ho := order_pos s
  have h : 0 ≤ (t:ℝ) := by exact_mod_cast (show 0 ≤ t by omega)
  apply (corner_le s hp ht).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (grid_le s t hp) (X_nonneg _ _ _)) (by positivity))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (line_le s t hp) (X_nonneg _ _ _)) (by positivity))

theorem nonempty (hl : 1 ≤ l) (hu : order s ≤ 2*l) (hp : 1 ≤ p) (ht : p < t) :
    (l*left s t p+Y s t 0)*((l+1)*right s t p+Z s t p 0) ≤
      X s t p*(l*(l+1)*grid s t p+2*l*line s t p) := by
  apply le_of_mul_le_mul_left _ (scale_pos s (show 0 ≤ t by omega))
  linarith only [grid_bound hl hu hp ht,line_bound hl hu hp ht,pay s hp ht]

theorem even_boundary (hl : 1 ≤ l) (hu : order s ≤ 2*l) (hp : 1 ≤ p) (t : ℤ) :
    (l*left s t p+Y s t 0)*((l+1)*right s t p+Z s t p 0) ≤
      X s t p*(l*(l+1)*grid s t p+2*l*line s t p) := by
  rcases lt_or_ge p t with ht|ht
  · exact nonempty hl hu hp ht
  have hz (i : ℤ) (hi : 0 ≤ i) : Z s t p i = 0 :=
    DimerSign.D_neg _ (by omega : t-p-i-1 < 0)
  have hr : right s t p = 0 := by
    apply sum_eq_zero
    intro i hi
    have := (mem_Icc.mp hi).1
    exact hz i (by omega)
  have hg : 0 ≤ grid s t p :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => X_nonneg _ _ _
  have hb : 0 ≤ line s t p := sum_nonneg fun i _ => X_nonneg _ _ _
  have hx := X_nonneg s t p
  have hl' : 0 ≤ l := by linarith
  rw [hr,hz 0 le_rfl,mul_zero,zero_add,mul_zero]
  positivity

end Patterns.Weighted.SmallSign
