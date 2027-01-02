import Patterns.AxisFlowExtra

/-!
# Incorporating the actual pattern length

The shorter of the two possible words has p = b + 4.
The coefficient of a single hit is then smaller. This
pays for the length shift even when b is only four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Recovery

variable {k T L M p q b : ℕ}

def cost (k L p b : ℕ) := (k+1)*L*(k+3)*p^2*b*(b-1)

def Safe (k L p b T : ℕ) : Prop :=
  cost k L p b < 4*Recovery.mass T b ∧ cost k L p b*(b+3) < 48*Recovery.mass T b

theorem Safe.transfer (h : Safe k M q b T) (he : L*p^2 ≤ M*q^2) :
    Safe k L p b T := by
  have hh : cost k L p b ≤ cost k M q b := by
    calc
      _ = (k+1)*(k+3)*b*(b-1)*(L*p^2) := by unfold cost; ring
      _ ≤ (k+1)*(k+3)*b*(b-1)*(M*q^2) := Nat.mul_le_mul_left _ he
      _ = _ := by unfold cost; ring
  exact ⟨hh.trans_lt h.1,(Nat.mul_le_mul_right _ hh).trans_lt h.2⟩

theorem four (hk : 3 ≤ k) (ht : T=2*k ∨ T=2*k+1) (hl : L ≤ k-2) :
    Safe k L 8 4 T := by
  have he : L*((k+3)*8^2) ≤ allowance k T*ceiling k 4 := by
    have h : (k+3)*8^2 ≤ (2*k-3)*ceiling k 4 := by
      change (k+3)*8^2 ≤ (2*k-3)*(49*(k+2))
      have := Nat.mul_le_mul_right (49*(k+2)) (show 3 ≤ 2*k-3 by omega)
      omega
    calc
      _ ≤ (k-2)*((2*k-3)*ceiling k 4) := Nat.mul_le_mul hl h
      _ = line k*ceiling k 4 := by rw [line,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold allowance; split <;> omega)
  have hh : cost k L 8 4 < 4*Recovery.mass T 4 := by
    simpa only [cost,Nat.mul_assoc] using combined hk (by decide : 2 ≤ 4) ht he
  exact ⟨hh,by omega⟩

theorem longer (hk : 3 ≤ k) (ht : T=2*k ∨ T=2*k+1) (hb : 5 ≤ b)
    (hl : L ≤ k-2) :
    Safe k L (b+4) b T := by
  have h : Safe k (allowance k T) (b+3) b T :=
    ⟨trial_limit hk hb ht,extra_limit hk hb ht⟩
  apply h.transfer
  have he : (b+4)^2 ≤ (2*k-3)*(b+3)^2 := by
    apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2*k-3))
    nlinarith
  calc
    _ ≤ (k-2)*((2*k-3)*(b+3)^2) := Nat.mul_le_mul hl he
    _ = line k*(b+3)^2 := by rw [line,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold allowance; split <;> omega)

end Patterns.Weighted.AxisFlow
