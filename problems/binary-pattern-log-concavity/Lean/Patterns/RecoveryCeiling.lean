import Patterns.RecoveryFlatOdd

/-!
# Parameter bounds for the two possible residual lengths

Only the second length needs any exceptional parameters removed.
At the first length the missing factor 2k-3 absorbs even the
unrestricted bound on the parameter factor.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

variable {P p j J k b : ℕ}

theorem bound_of (hj : j ≤ J) (hp : P ≤ p) :
    (j+2)*P^2 ≤ (J+2)*p^2 :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hp _)

theorem first (hk : 3 ≤ k) (hp : P ≤ p) (hj : j ≤ P) (hi : j ≤ k+1)
    (hb : 2 ≤ b) (he : p=b+4) :
    (j+2)*P^2 ≤ (2*k-3)*ceiling k b := by
  have h : 3 ≤ 2*k-3 := by omega
  rcases (by omega : b=2 ∨ b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|rfl|h'
  · exact (bound_of (by omega : j ≤ 6) (by omega : P ≤ 6)).trans
      ((by decide : (6+2)*6^2 ≤ 3*125).trans (Nat.mul_le_mul_right _ h))
  · exact (bound_of (by omega : j ≤ 7) (by omega : P ≤ 7)).trans
      ((by decide : (7+2)*7^2 ≤ 3*180).trans (Nat.mul_le_mul_right _ h))
  · apply (bound_of (by omega : j ≤ 8) (by omega : P ≤ 8)).trans
    exact (by decide : (8+2)*8^2 ≤ 3*(49*5)).trans
      (Nat.mul_le_mul h (Nat.mul_le_mul_left 49 (show 5 ≤ k+2 by omega)))
  have hw : (b+4)^2 ≤ 3*(b+3)^2 := by
    apply le_of_lt
    apply gap (2*b^2+10*b+11) (by positivity)
    ring
  rw [ceiling,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  calc
    _ ≤ (k+3)*(b+4)^2 := bound_of hi (show P ≤ b+4 by omega)
    _ ≤ (k+3)*((2*k-3)*(b+3)^2) := Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right _ h))
    _ = _ := by ring

theorem second (hk : 3 ≤ k) (hp : P ≤ p) (hi : j ≤ k+1)
    (hs : P ≤ 6 → j ≤ 3) (ht : P=7 → j ≤ k)
    (hb : 2 ≤ b) (he : p=b+3) :
    (j+2)*P^2 ≤ ceiling k b := by
  rcases (by omega : b=2 ∨ b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|rfl|h'
  · exact bound_of (hs (by omega)) (show P ≤ 5 by omega)
  · exact bound_of (hs (by omega)) (show P ≤ 6 by omega)
  · have h : j ≤ k := by by_cases h : P=7; exact ht h; exact (hs (by omega)).trans hk
    change (j+2)*P^2 ≤ 49*(k+2)
    rw [Nat.mul_comm 49]
    exact bound_of h (show P ≤ 7 by omega)
  rw [ceiling,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact bound_of hi (show P ≤ b+3 by omega)

end Patterns.Weighted.Recovery
