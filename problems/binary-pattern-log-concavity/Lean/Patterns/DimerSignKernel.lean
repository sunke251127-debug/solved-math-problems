import Patterns.DimerSignChoose

/-!
# The unbounded-parts kernel and Pascal's telescoping identity

The variable x is the slack in the length constraint. Using integers
makes the product identity valid even when a neighbor vanishes.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {x y : ℤ}

def D (s : ℕ) (x : ℤ) := bin (s+x) s

theorem D_nonneg (s : ℕ) (x : ℤ) : 0 ≤ D s x := bin_nonneg _ _

theorem D_neg (s : ℕ) (hx : x < 0) : D s x = 0 :=
  bin_out (.inr (by omega))

theorem D_pos (s : ℕ) (hx : 0 ≤ x) : 0 < D s x :=
  bin_pos (by omega) (by omega)

theorem D_nat (s v : ℕ) : D s v = ((s+v).choose s:ℝ) := by
  rw [D,← Nat.cast_add,bin_nat]

theorem D_step (s : ℕ) (x : ℤ) :
    D (s+1) (x+1) = D (s+1) x + D s (x+1) := by
  unfold D
  rw [Nat.cast_add,Nat.cast_one,show (s:ℤ)+1+(x+1)=s+(x+1)+1 by omega,
    pascal _ _ (by omega),show (s:ℤ)+1+x=s+(x+1) by omega,add_comm]

theorem D_raise (s : ℕ) (x : ℤ) :
    D (s+1) x * ((s:ℝ)+1) = D s x * ((s:ℝ)+x+1) := by
  have he := diagonal ((s:ℤ)+x) s
  push_cast at he
  unfold D
  rw [Nat.cast_add,Nat.cast_one,show (s:ℤ)+1+x=s+x+1 by omega]
  exact he

theorem D_ratio (s : ℕ) (x : ℤ) :
    D s (x+1) * ((x:ℝ)+1) = D s x * ((s:ℝ)+x+1) := by
  have he := vertical ((s:ℤ)+x+1) s
  rw [add_sub_cancel_right] at he
  push_cast at he
  rw [show (s:ℝ)+x+1-s=x+1 by ring] at he
  unfold D
  rw [← add_assoc]
  exact he.symm

def H (s : ℕ) (x y : ℤ) := D s x * D (s+1) y

theorem telescope (s : ℕ) (x y : ℤ) :
    D (s+1) x * D (s+1) y - D s (x+1) * D (s+2) (y-1) =
      H (s+1) x y - H (s+1) (x+1) (y-1) := by
  have he := D_step (s+1) (y-1)
  rw [sub_add_cancel] at he
  rw [H,H,he,D_step s x]
  ring

end Patterns.Weighted.DimerSign
