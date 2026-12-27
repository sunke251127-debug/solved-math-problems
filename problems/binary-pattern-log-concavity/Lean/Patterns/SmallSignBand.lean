import Patterns.SmallSignSavings

/-!
# Summing the pure and mixed comparisons

The grid contains two positive shifts. The line contains one.
Only a single entry of each sum will be needed at the corner.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Finset

variable {p t : ℤ} {s : ℕ} {l : ℝ}

def grid (s : ℕ) (t p : ℤ) :=
  ∑ i ∈ Icc 1 p, ∑ j ∈ Icc 1 p, X s t (i+j)

def line (s : ℕ) (t p : ℤ) := ∑ i ∈ Icc 1 p, X s t i

def left (s : ℕ) (t p : ℤ) := ∑ i ∈ Icc 1 p, Y s t i

def right (s : ℕ) (t p : ℤ) := ∑ i ∈ Icc 1 p, Z s t p i

theorem line_le (s : ℕ) (t : ℤ) (hp : 1 ≤ p) : X s t 1 ≤ line s t p := by
  exact single_le_sum (f:=X s t) (fun i _ => X_nonneg _ _ i) (mem_Icc.mpr ⟨le_rfl,hp⟩)

theorem grid_le (s : ℕ) (t : ℤ) (hp : 1 ≤ p) : X s t 2 ≤ grid s t p := by
  have h : (1:ℤ) ∈ Icc 1 p := mem_Icc.mpr ⟨le_rfl,hp⟩
  have he : X s t (1+1) ≤ ∑ j ∈ Icc 1 p, X s t (1+j) :=
    single_le_sum (f:=fun j => X s t (1+j)) (fun j _ => X_nonneg _ _ _) h
  rw [show (1:ℤ)+1=2 by decide] at he
  exact he.trans (single_le_sum (f:=fun i => ∑ j ∈ Icc 1 p, X s t (i+j))
    (fun i _ => sum_nonneg fun j _ => X_nonneg _ _ _) h)

theorem grid_bound (hl : 1 ≤ l) (hu : order s ≤ 2*l) (hp : 1 ≤ p) (ht : p < t) :
    l*(l+1)*(scale s t*(left s t p*right s t p)) +
      order s*((t:ℝ)+1)*(X s t p*grid s t p) ≤
        l*(l+1)*(scale s t*(X s t p*grid s t p)) := by
  have he := sum_le_sum (s:=Icc 1 p) fun i hi =>
    sum_le_sum (s:=Icc 1 p) fun j hj =>
      pure hl hu hp ht (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
        (le_trans (show (0:ℤ) ≤ 1 by decide) (mem_Icc.mp hj).1)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at he
  exact he

theorem line_bound (hl : 1 ≤ l) (hu : order s ≤ 2*l) (hp : 1 ≤ p) (ht : p < t) :
    l*(scale s t*(left s t p*Z s t p 0)) +
      (l+1)*(scale s t*(Y s t 0*right s t p)) +
        2*order s^2*(X s t p*line s t p) ≤ 2*l*(scale s t*(X s t p*line s t p)) := by
  have he := sum_le_sum (s:=Icc 1 p) fun i hi =>
    mixed hl hu hp ht (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at he
  exact he

end Patterns.Weighted.SmallSign
