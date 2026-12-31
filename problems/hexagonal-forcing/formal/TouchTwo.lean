import TouchEnds
import TightSpread

/-! Arrange the occupied end consistently and combine both boundary outcomes with the strict interior estimates. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem split_turn (x a y : ℕ) :
    excess (duo x 1 a 1 y)=excess (duo y 1 a 1 x) := by
  rw [split_form,split_form,duo_len,duo_len,add_comm x y,spread_turn 4 4 2]

theorem left42 (p : 3≤n)
    (l : (duo 0 1 a 1 y).length=n+1) (z : (duo i 1 b 1 j).length=n+1)
    (e : |excess (duo 0 1 a 1 y)-excess (duo i 1 b 1 j)|≤scaleD n (distTwo n)) :
    Near n 2 (excess (duo 0 1 a 1 y)) (excess (duo i 1 b 1 j)) := by
  have k := (tight_two (by omega) e).zero p
  rw [split_diff l z] at k
  rcases left_zero (close42 (Nat.succ_pos _) (Nat.succ_pos _) k) with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact touch42 p l z e
  rw [split_turn i] at e ⊢
  exact touch42 p l (by rw [duo_len] at l z ⊢;omega) e

theorem sharp_split (p : 3≤n)
    (l : (duo x 1 a 1 y).length=n+1) (z : (duo i 1 b 1 j).length=n+1)
    (e : |excess (duo x 1 a 1 y)-excess (duo i 1 b 1 j)|≤scaleD n (distTwo n)) :
    Near n 2 (excess (duo x 1 a 1 y)) (excess (duo i 1 b 1 j)) := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact left42 p l z e
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · rw [split_turn x] at e ⊢
    exact left42 p (by rw [duo_len] at l z ⊢;omega) z e
  apply Or.inl
  rw [← sub_eq_zero,split_diff l z]
  rw [split_diff l z] at e
  rw [duo_len] at l z
  have g := tight_two (by omega) e
  have k := no_zero hx hy (close42 (Nat.succ_pos _) (Nat.succ_pos _) (g.zero p))
  exact sub_eq_zero.mpr (tight42 hx hy k.1 k.2 (Nat.succ_pos _) (Nat.succ_pos _)
    (by omega) (by omega) g)

theorem sharp_double (p : 3≤n)
    (l : (duo x 2 a 1 y).length=n+1) (z : (duo i 2 b 1 j).length=n+1)
    (e : |excess (duo x 2 a 1 y)-excess (duo i 2 b 1 j)|≤scaleD n (distThree n)) :
    Near n 3 (excess (duo x 2 a 1 y)) (excess (duo i 2 b 1 j)) := by
  have g := tight_three (by omega) e
  rw [double_diff l z] at g
  have k := close63 (Nat.succ_pos _) (Nat.succ_pos _) (g.zero p)
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · have h := k.1.mp rfl
    subst i
    exact touch43 p l z e
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · have h := k.2.mp rfl
    subst j
    exact touch63 p l z e
  apply Or.inl
  rw [← sub_eq_zero,double_diff l z]
  rw [duo_len] at l z
  exact sub_eq_zero.mpr (tight63 hx hy (by omega) (by omega)
    (Nat.succ_pos _) (Nat.succ_pos _) (by omega) (by omega) g)

end
end Hex.Honey.Low
