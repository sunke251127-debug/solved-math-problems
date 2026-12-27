import Patterns.FixedRateGain
import Patterns.FixedRatePair
import Patterns.RecoveryCompare

/-!
# Clearing the three counts for positive middle degree

For p≥6 the normalized slope times p² is strictly below
four when the middle degree is positive. The proof uses
integer counts, including both boundary conventions.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

theorem positive_integer {p k q m v N T b L M R : ℕ}
    (hp : 6 ≤ p) (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hn : N = q+m) (hk : k ≤ N+m) (ht : 2*N-1 ≤ T)
    (hs : v ≤ 1) (hb : 2 ≤ b) (he : b=p-4+v)
    (hl : L ≤ (N-2).choose (m+1)*ways (T-4) v)
    (hc : (N-1).choose m*ways T b ≤ M)
    (hr : R ≤ (N+1).choose m*ways (T+2) (b-2)) :
    (k+1)*L*R*((k+2)*p^2) < 4*M^2 := by
  have hu : 4 ≤ N := by omega
  have h₁ := slots_pair hq hm hn hk
  apply squeeze (d:=Recovery.cost N) (A:=gain N*(N+3)*(ways (T-4) v*p^2)) hb
    (Nat.choose_pos (by omega : m ≤ N-1)) hc hr
  · calc
      _ ≤ Recovery.cost N*(k+1)*((N-2).choose (m+1)*ways (T-4) v)*(N+1).choose m*
          ((k+2)*p^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
      _ = Recovery.cost N*(k+1)*(k+2)*(N-2).choose (m+1)*(N+1).choose m*
          (ways (T-4) v*p^2) := by ring
      _ ≤ gain N*(N+3)*((N-1).choose m)^2*(ways (T-4) v*p^2) :=
        Nat.mul_le_mul_right _ h₁
      _ = _ := by ring
  exact remainders hp hu ht hs he

end Patterns.Weighted.FixedRate
