import Patterns.LengthRectangle

/-! A single counterexample kernel for every rational slope greater
than one. A part of length i has i possible marks. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def linearPart (i : ℕ) : ℝ := i

theorem linear_kernel : Kernel linearPart := by
  refine ⟨by simp [linearPart],fun i => by unfold linearPart; positivity,?_⟩
  intro i j d hij
  simp only [linearPart,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : (i:ℝ) ≤ j)
    (Nat.cast_nonneg (α := ℝ) d)]

private theorem two_units : delay linearPart 1 = unitPart ⊛ unitPart := by
  rw [← parts_two]
  funext n
  cases n with
  | zero => simp [delay,linearPart,(unit_kernel.factors 2 (by omega)).reg.zero]
  | succ n => simp [delay,linearPart,unit_choose]

theorem parts_double (m : Coeffs) (s : ℕ) (hs : 1 ≤ s) :
    parts (m ⊛ m) s = parts m (s+s) := by
  induction s,hs using Nat.le_induction with
  | base => rw [parts_one,parts_two]
  | succ s _ ih =>
    rw [parts,ih,show s+1+(s+1)=s+s+1+1 by omega,assoc]
    rfl

theorem linear_formula (s n : ℕ) (hs : 1 ≤ s) :
    parts linearPart s n = ((n+s-1).choose (s+s-1):ℝ) := by
  have he := congrFun (linear_kernel.delay_parts 1 hs) (n+s)
  rw [two_units,parts_double unitPart s hs,unit_formula (by omega) (by omega),
    one_mul,delay,Nat.add_sub_cancel] at he
  exact he.symm

private theorem rising_choose (n s : ℕ) (hs : 1 ≤ s) (k : ℕ) :
    ((n+k-1).choose (s+k-1):ℝ) =
      ((n-1).choose (s-1):ℝ) * ∏ i ∈ range k, ((n:ℝ)+i)/(s+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,← mul_assoc,← ih,← add_assoc,← add_assoc,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
    by_cases hh : n=0 ∧ k=0
    · obtain ⟨rfl,rfl⟩ := hh
      simp [Nat.choose_eq_zero_of_lt hs]
    have ht := Nat.add_one_mul_choose_eq (n+k-1) (s+k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n+k),Nat.sub_add_cancel (by omega : 1 ≤ s+k)] at ht
    have hz : 0 < (s:ℝ) := by exact_mod_cast hs
    have he := congrArg (Nat.cast : ℕ → ℝ) ht
    simp only [Nat.cast_mul,Nat.cast_add] at he
    field_simp
    linarith only [he]

theorem linear_normalized (s n : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) :
    normalized linearPart n s = ∏ i ∈ range s, ((n:ℝ)+i)/(s+i) := by
  have ht : 0 < ((n-1).choose (s-1):ℝ) := by
    exact_mod_cast Nat.choose_pos (show s-1 ≤ n-1 by omega)
  rw [normalized,linear_formula s n hs,rising_choose n s hs s,mul_div_cancel_left₀ _ ht.ne']

end Patterns.Length
