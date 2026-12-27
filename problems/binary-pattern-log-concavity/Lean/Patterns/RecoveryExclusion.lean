import Patterns.RecoveryPositive
import Patterns.RecoverySlots
import Patterns.RecoveryCompare

/-!
# A strict slope bound for every positive middle degree

The width p only has to be at least the two thresholds P and j.
For each degree, both possible residual lengths are covered.
This proof uses only inequalities on natural numbers.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

theorem positive_bound {p j P k q m v N T b L M R : ℕ}
    (hp : 5 ≤ p) (hP : P ≤ p) (hj : j ≤ p) (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hn : N = q+m) (hk : k ≤ N+m) (ht : 2*N-1 ≤ T)
    (hs : v ≤ 1) (hb : 2 ≤ b) (he : b=p-4+v)
    (hl : L ≤ (N-2).choose (m+1)*ways (T-4) v)
    (hc : (N-1).choose m*ways T b ≤ M)
    (hr : R ≤ (N+1).choose m*ways (T+2) (b-2)) :
    (k+1)*L*R*((j+2)*P^2) < 4*M^2 := by
  have hu : 4 ≤ N := by omega
  have h₁ := slots hq hm hn hk
  have h₂ := shift_weight (by omega : 7 ≤ T) hb hs he hp hj
  have h₃ := positive hu hb ht
  apply squeeze (d:=cost N) (A:=gain N*(T-3)*((b+3)^2*(b+5))) hb
    (Nat.choose_pos (by omega : m ≤ N-1)) hc hr
  · calc
      _ ≤ cost N*(k+1)*((N-2).choose (m+1)*ways (T-4) v)*(N+1).choose m*((j+2)*p^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 2))
      _ = cost N*(k+1)*(N-2).choose (m+1)*(N+1).choose m*
          (ways (T-4) v*((j+2)*p^2)) := by ring
      _ ≤ gain N*((N-1).choose m)^2*((T-3)*((b+3)^2*(b+5))) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  rw [show gain N*(T-3)*((b+3)^2*(b+5))*b*(b-1) =
    gain N*(T-3)*weight true b by rw [weight_more]; ring]
  exact h₃

end Patterns.Weighted.Recovery
