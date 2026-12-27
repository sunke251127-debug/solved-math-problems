import Patterns.DimerSignMultiply
import Patterns.SpaceValue

/-!
# A polynomial for the literal determinant at any extra length

Keep the original binary word, score and orientation. Extend the
word coefficients by zero before doing either convolution. The same
integer r bounds both products, including at the first score.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Axis Joint Finset DimerSign

variable {c : Center} {k m : ℕ} {i : ℤ} {z : ℝ}

def R (c : Center) := c.k+rowShift c

def entryAt (c : Center) (k : ℕ) (i : ℤ) :=
  if 0 ≤ i then Space.coeff c k i.toNat else 0

def det (c : Center) (t : ℤ) :=
  convolve t (entryAt c c.k) (entryAt c c.k) -
    convolve t (entryAt c (c.k-1)) (entryAt c (c.k+1))

theorem entry_nat (c : Center) (k i : ℕ) : entryAt c k i = Space.coeff c k i := by
  simp [entryAt]

theorem entry_bounds (h : entryAt c k i ≠ 0) :
    0 ≤ i ∧ 2*i ≤ ((k+rowShift c:ℕ):ℤ) := by
  by_cases hi : 0 ≤ i
  · refine ⟨hi,?_⟩
    by_contra! he
    rw [entryAt,if_pos hi,Space.coeff,Space.term_over (by omega : k+rowShift c < 2*i.toNat)] at h
    exact h rfl
  exact (h (if_neg hi)).elim

theorem entries (h : Space.atMost c k m) : Supported (entryAt c k) m := by
  intro i hi
  have hh := (entry_bounds hi).1
  refine ⟨hh,?_⟩
  by_contra! he
  rw [entryAt,if_pos hh,h i.toNat (by omega)] at hi
  exact hi rfl

theorem eval_entry (c : Center) (hz : 0 ≤ z) (h : k ≤ c.k+1) :
    c.row z k = evaluate (R c) (entryAt c k) z := by
  have hk := c.hk
  rw [← Space.literal c hz k (R c) (by unfold R; omega)]
  unfold evaluate Space.series
  apply sum_congr rfl
  intro i _
  rw [entry_nat,mul_comm]
  rfl

theorem within (c : Center) (h : k ≤ c.k+1) : Supported (entryAt c k) (R c) := by
  intro i hi
  have hk := c.hk
  have := entry_bounds hi
  unfold R
  omega

theorem polynomial (c : Center) (hz : 0 ≤ z) :
    c.row z c.k ^ 2 - c.row z (c.k-1) * c.row z (c.k+1) =
      evaluate (R c) (det c) z := by
  have hm := within c (k:=c.k) (by omega)
  have hl := within c (k:=c.k-1) (by omega)
  have hr := within c (k:=c.k+1) le_rfl
  have h₁ (i j : ℤ) (hi : entryAt c c.k i ≠ 0) (hj : entryAt c c.k j ≠ 0) :
      i+j ≤ R c := by
    have := entry_bounds hi
    have := entry_bounds hj
    unfold R
    omega
  have h₂ (i j : ℤ) (hi : entryAt c (c.k-1) i ≠ 0) (hj : entryAt c (c.k+1) j ≠ 0) :
      i+j ≤ R c := by
    have hk := c.hk
    have := entry_bounds hi
    have := entry_bounds hj
    unfold R
    omega
  rw [eval_entry c hz (k:=c.k) (by omega),eval_entry c hz (k:=c.k-1) (by omega),
    eval_entry c hz (k:=c.k+1) le_rfl,sq,multiply hm hm h₁,multiply hl hr h₂]
  unfold evaluate
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul]
  rfl

end Patterns.Weighted.SmallSign
