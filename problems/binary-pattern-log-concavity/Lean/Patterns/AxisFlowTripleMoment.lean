import Patterns.AxisFlowTripleFactor

/-!
# A binomial majorant and minorant for the sum

Width three makes a dimer consume exactly one
unit of excess. The two independent contributions
combine to give a factor z + 2 at every unit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

def tripleMoment (u : ℕ) (z : ℝ) (j i : ℕ) :=
  z^i*((j.choose i:ℝ)*((u:ℝ)^i*((↑(2*u:ℕ):ℝ)^(j-i))))

theorem triple_moment (u j : ℕ) (z : ℝ) :
    ∑ i ∈ range (j+1), tripleMoment u z j i = ((z+2)*u)^j := by
  rw [add_mul,add_pow]
  apply sum_congr rfl
  intro i _
  rw [tripleMoment,Nat.cast_mul,Nat.cast_ofNat,mul_pow z]
  ring

theorem triple_moment_low (hz : 0 ≤ z) (hb : b ≤ 1) (hi : i ≤ j)
    (hu : u+2*j+1 ≤ r) (hv : 2*u+2*j+1 ≤ s+r) (hn : n=s+r+j) :
    tripleMoment u z j i ≤ (j.factorial:ℝ)*(z^i*term 3 b s n r i b) := by
  rw [tripleMoment,mul_left_comm (j.factorial:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (triple_term_lower hb (by omega : 2*i < r) (by omega : n=s+r+i+(j-i)))
    (Nat.cast_nonneg (α:=ℝ) j.factorial))
  exact triple_factor_low hi (by omega) (by omega)

theorem triple_moment_high (hz : 0 ≤ z) (hb : b ≤ 1) (hi : i ≤ j)
    (hr : 2*j < r) (hu : r ≤ u) (hv : n ≤ 2*u) (hn : n=s+r+j) :
    (j.factorial:ℝ)*(z^i*term 3 b s n r i b) ≤ tripleMoment u z j i := by
  rw [tripleMoment,mul_left_comm (j.factorial:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  apply (mul_le_mul_of_nonneg_left
    (triple_term_upper hb (by omega : 2*i < r) (by omega : n=s+r+i+(j-i)))
    (Nat.cast_nonneg (α:=ℝ) j.factorial)).trans
  exact triple_factor_high hi (by omega) (by omega)

end Patterns.Weighted.AxisFlow
