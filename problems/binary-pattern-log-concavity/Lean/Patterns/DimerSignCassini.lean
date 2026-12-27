import Patterns.DimerSignMass

/-!
# An exact total mass identity

The sign of the excess pair mass alternates with the shorter
central length. At every lower degree the total masses agree.
The identity permits any nonnegative length difference.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {a h t : ℤ}

def difference (a h t : ℤ) :=
  massAt a (a+h) t - massAt (a-1) (a+h+1) t

theorem negative_length (h t : ℤ) : massAt (-1) h t = 0 := by
  apply sum_eq_zero
  intro i hi
  have hu := (mem_Icc.mp hi).1
  rw [W_out (by omega : i < 0 ∨ -1 < 2*i),zero_mul]

theorem alternate (ha : 0 ≤ a) (hh : 0 ≤ h) (t : ℤ) :
    difference (a+1) h t = -difference a h (t-1) := by
  rw [difference,difference,add_sub_cancel_right,show a+1+h=a+h+1 by omega]
  rw [mass_swap (a+1) (a+h+1),mass_step _ ha,
    mass_step a (show 0 ≤ a+h+1 by omega),add_sub_cancel_right]
  rw [mass_swap (a+h+1) a,mass_swap (a+h+1) (a-1)]
  ring

theorem cassini (a : ℕ) (hh : 0 ≤ h) (t : ℤ) :
    difference a h t = (-1:ℝ)^a * massAt 0 h (t-a) := by
  induction a generalizing t with
  | zero => simp [difference,negative_length]
  | succ a ih =>
    rw [Nat.cast_succ,alternate (by omega) hh,ih,show t-1-a=t-(a+1:ℤ) by omega,
      pow_succ]
    ring

theorem mass_equal (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : t < a) :
    massAt (a-1) (a+h+1) t = massAt a (a+h) t := by
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, a=(b:ℤ) := ⟨a.toNat,by omega⟩
  have hv : Icc (0:ℤ) (t-b) = ∅ := by
    ext i
    simp only [mem_Icc,notMem_empty,iff_false]
    omega
  have he := cassini b hh t
  have hm : massAt 0 h (t-b)=0 := by rw [massAt,hv,sum_empty]
  rw [difference,hm,mul_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem mass_even (hh : 0 ≤ h) (b : ℕ) :
    0 ≤ difference (2*(b:ℤ)) h t := by
  rw [show 2*(b:ℤ)=((2*b:ℕ):ℤ) by omega,cassini _ hh,pow_mul,show (-1:ℝ)^2=1 by norm_num,one_pow,one_mul]
  exact sum_nonneg fun i _ => mul_nonneg (W_nonneg _ _) (W_nonneg _ _)

end Patterns.Weighted.DimerSign
