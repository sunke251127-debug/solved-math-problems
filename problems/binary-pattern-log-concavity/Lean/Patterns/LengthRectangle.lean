import Patterns.LengthGrid

/-! A rectangular comparison in part count and excess. It
includes arbitrary, unequal changes in the two directions. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s t a b : ℕ}

private theorem inc (hm : Kernel m) (hs : 1 ≤ s) (hst : s ≤ t) (h : b ≤ a) :
    grid m s a * grid m (t+1) b ≤ grid m (s+1) a * grid m t b := by
  induction t,hst using Nat.le_induction with
  | base => rw [mul_comm (grid m (s+1) a)]; exact hm.grid_tp hs h
  | succ t hst ih =>
    have ht := hs.trans hst
    by_cases hp : 0 < grid m s a * grid m (t+1+1) b
    · have hl := pos_of_mul_pos_left hp (grid_nn hm (by omega) _)
      have hr := pos_of_mul_pos_right hp (grid_nn hm hs _)
      have hu := hm.filled hs hl hr hst (by omega) le_rfl h
      have hh : grid m t b * grid m (t+1+1) b ≤ grid m (t+1) b^2 := by
        unfold grid
        rw [show t+1+1+b=t+b+2 by omega,show t+1+b=t+b+1 by omega]
        exact hm.fixed_excess ht (by omega)
      apply le_of_mul_le_mul_right _ hu
      linarith only [mul_le_mul_of_nonneg_left hh hl.le,
        mul_le_mul_of_nonneg_right ih (grid_nn hm (by omega : 1 ≤ t+1) b)]
    · exact (le_of_not_gt hp).trans
        (mul_nonneg (grid_nn hm (by omega) _) (grid_nn hm (by omega) _))

private theorem dec (hm : Kernel m) (hs : 1 ≤ s) (hst : s ≤ t) (h : b ≤ a) :
    grid m s (a+1) * grid m t b ≤ grid m s a * grid m t (b+1) := by
  induction t,hst using Nat.le_induction with
  | base =>
    unfold grid
    rw [← add_assoc,← add_assoc,mul_comm (normalized m (s+a) s)]
    exact hm.length hs (by omega) (by omega)
  | succ t hst ih =>
    have ht := hs.trans hst
    by_cases hp : 0 < grid m s (a+1) * grid m (t+1) b
    · have hl := pos_of_mul_pos_left hp (grid_nn hm (by omega) _)
      have hr := pos_of_mul_pos_right hp (grid_nn hm hs _)
      have hu := hm.filled hs hl hr hst (by omega) le_rfl (by omega)
      have hh := hm.grid_tp ht (Nat.le_succ b)
      apply le_of_mul_le_mul_right _ hu
      linarith only [mul_le_mul_of_nonneg_left hh (grid_nn hm hs a),
        mul_le_mul_of_nonneg_right ih hr.le]
    · exact (le_of_not_gt hp).trans
        (mul_nonneg (grid_nn hm hs _) (grid_nn hm (by omega) _))

/-- Oppositely ordered corners and any two intermediate points
with the same coordinate sums. -/
theorem Kernel.rectangle (hm : Kernel m) (hs : 1 ≤ s) (hst : s ≤ t) (h : b ≤ a)
    (u v : ℕ) : grid m s (a+v) * grid m (t+u) b ≤
      grid m (s+u) a * grid m t (b+v) := by
  have ht := hs.trans hst
  induction u with
  | zero =>
    simp only [add_zero]
    induction v with
    | zero => simp
    | succ v ih =>
      rw [← add_assoc,← add_assoc]
      by_cases hp : 0 < grid m s (a+v+1) * grid m t b
      · have hl := pos_of_mul_pos_left hp (grid_nn hm ht _)
        have hr := pos_of_mul_pos_right hp (grid_nn hm hs _)
        have hu := hm.filled hs hl hr hst le_rfl (by omega : b ≤ b+v) (by omega)
        have hh := dec hm hs hst (by omega : b+v ≤ a+v)
        apply le_of_mul_le_mul_right _ hu
        linarith only [mul_le_mul_of_nonneg_right hh hr.le,
          mul_le_mul_of_nonneg_right ih (grid_nn hm ht (b+v+1))]
      · exact (le_of_not_gt hp).trans (mul_nonneg (grid_nn hm hs _) (grid_nn hm ht _))
  | succ u ih =>
    rw [← add_assoc,← add_assoc]
    by_cases hp : 0 < grid m s (a+v)*grid m (t+u+1) b
    · have hl := pos_of_mul_pos_left hp (grid_nn hm (by omega) _)
      have hr := pos_of_mul_pos_right hp (grid_nn hm hs _)
      have hu := hm.filled hs hl hr (by omega : s ≤ t+u) (by omega) le_rfl (by omega)
      have hh := inc hm (by omega : 1 ≤ s+u) (by omega : s+u ≤ t+u) h
      apply le_of_mul_le_mul_right _ hu
      linarith only [mul_le_mul_of_nonneg_left hh (grid_nn hm ht (b+v)),
        mul_le_mul_of_nonneg_right ih hr.le]
    · exact (le_of_not_gt hp).trans (mul_nonneg (grid_nn hm (by omega) _) (grid_nn hm ht _))

theorem Kernel.line (hm : Kernel m) (hs : 1 ≤ s) (u v : ℕ) (hvu : v ≤ u)
    {n : ℕ} (hn : s+2*u ≤ n+2*v) :
    normalized m n s * normalized m (n+2*v) (s+2*u) ≤ normalized m (n+v) (s+u)^2 := by
  let e := n+2*v-(s+2*u)
  have h := hm.rectangle hs (by omega : s ≤ s+u) (by omega : e ≤ e+(u-v)) u (u-v)
  unfold grid at h
  rw [show s+(e+(u-v)+(u-v))=n by unfold e; omega,
    show s+u+u+e=n+2*v by unfold e; omega,show s+u+u=s+2*u by omega,
    show s+u+(e+(u-v))=n+v by unfold e; omega,← sq] at h
  exact h

end Patterns.Length
