import Patterns.DimerSignKernel

/-!
# Ratios needed at the last two coefficients

The only slack that must be nonnegative is the middle one.
The identities for right neighbors are valid also at slack zero
and one because all binomials are extended by zero.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {w : ℤ}

theorem upper_shift (s : ℕ) (w : ℤ) :
    D (s+1) (w-1) = D s w * ((w:ℝ)/(s+1)) := by
  have he := horizontal ((s:ℤ)+w) s
  push_cast at he
  rw [add_sub_cancel_left] at he
  rw [D,D,Nat.cast_add,Nat.cast_one,show (s:ℤ)+1+(w-1)=s+w by omega,
    ← mul_div_assoc,eq_div_iff (by positivity)]
  exact he

theorem lower_shift (s : ℕ) (hw : 0 ≤ w) :
    D s (w+1) = D (s+1) w * (((s:ℝ)+1)/(w+1)) := by
  have he := horizontal ((s:ℤ)+1+w) s
  push_cast at he
  rw [show (s:ℝ)+1+w-s=w+1 by ring] at he
  have hp : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  rw [D,D,Nat.cast_add,Nat.cast_one,show (s:ℤ)+(w+1)=s+1+w by omega,
    ← mul_div_assoc,eq_div_iff (by positivity)]
  exact he.symm

theorem ahead (s : ℕ) (hw : 0 ≤ w) :
    D s (w+1) = D s w * (((s:ℝ)+w+1)/(w+1)) := by
  have hp : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  rw [← mul_div_assoc,eq_div_iff (by positivity),D_ratio]

theorem behind (s : ℕ) (hw : 0 ≤ w) :
    D (s+1) (w-1) = D (s+1) w * ((w:ℝ)/(s+1+w)) := by
  have hp : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  have he := D_ratio (s+1) (w-1)
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one,sub_add_cancel,Nat.cast_add,Nat.cast_one,
    show (s:ℝ)+1+(w-1)+1=s+1+w by ring] at he
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  exact he.symm

theorem left_two (s : ℕ) (hw : 0 ≤ w) :
    D s (w+2) = D (s+1) w *
      (((s:ℝ)+1)*(s+1+w+1)/((w+1)*(w+2))) := by
  rw [show w+2=w+1+1 by omega,ahead s (show 0 ≤ w+1 by omega),lower_shift s hw,
    Int.cast_add,Int.cast_one]
  have hp : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  field_simp
  <;> ring

theorem right_two (s : ℕ) (hw : 0 ≤ w) :
    D (s+2) (w-2) = D (s+1) w *
      ((w:ℝ)*(w-1)/(((s:ℝ)+1+w)*(s+2))) := by
  rw [show w-2=w-1-1 by omega,upper_shift (s+1) (w-1),behind s hw,
    Int.cast_sub,Int.cast_one,Nat.cast_add,Nat.cast_one]
  rw [mul_assoc,div_mul_div_comm]
  ring

end Patterns.Weighted.DimerSign
