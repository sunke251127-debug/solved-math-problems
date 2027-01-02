import Patterns.FixedRateSlots
import Patterns.FixedRateMass

/-!
# Cancelling the common binomial from the short neighbors

The additional factor J is one in the general estimate.
For a zero remainder one can retain J=T−3. Keeping the
comparison integral permits the same proof for both cases.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

variable {q N m k T b v J L M R : ℕ}

theorem count_bound (hn : 3 ≤ N) (ht : 2*N-1 ≤ T) :
    8*((N+1)*(N+2)*(N-2))*(T-3) ≤ FixedRate.cost T := by
  have a := Nat.mul_le_mul (show 2*(N+1) ≤ T+3 by omega)
    (show 2*(N+2) ≤ T+5 by omega)
  have b := Nat.mul_le_mul a (show 2*(N-2) ≤ T-3 by omega)
  calc
    _ = 2*(N+1)*(2*(N+2))*(2*(N-2))*(T-3) := by ring
    _ ≤ (T+3)*(T+5)*(T-3)*(T-3) := Nat.mul_le_mul_right _ b
    _ = _ := by rw [FixedRate.cost]; ring

theorem left_bound (hq : 3 ≤ q) (hn : N = q+m) (hk : k ≤ N+m)
    (ht : 2*N-1 ≤ T) (hv : ways (T-4) v*J ≤ T-3)
    (hl : L ≤ (N-2).choose (m+1)*ways (T-4) v) :
    8*(k+1)*(k+2)*L*(N+1).choose m*J ≤
      FixedRate.cost T*((N-1).choose m)^2 := by
  calc
    _ ≤ 8*(k+1)*(k+2)*((N-2).choose (m+1)*ways (T-4) v)*(N+1).choose m*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
    _ = 8*((k+1)*(k+2)*(N-2).choose (m+1)*(N+1).choose m)*(ways (T-4) v*J) := by ring
    _ ≤ 8*((N+1)*(N+2)*(N-2)*((N-1).choose m)^2)*(T-3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (combine hq hn hk)) hv
    _ = 8*((N+1)*(N+2)*(N-2))*(T-3)*((N-1).choose m)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (count_bound (by omega : 3 ≤ N) ht)

theorem short_integer (hq : 3 ≤ q) (hn : N = q+m) (hk : k ≤ N+m)
    (ht : 2*N-1 ≤ T) (hb : 2 ≤ b) (hv : ways (T-4) v*J ≤ T-3)
    (hl : L ≤ (N-2).choose (m+1)*ways (T-4) v)
    (hm : (N-1).choose m*ways T b ≤ M)
    (hr : R ≤ (N+1).choose m*ways (T+2) (b-2)) :
    8*(k+1)*(k+2)*L*R*J*Recovery.mass T b ≤ FixedRate.cost T*b*(b-1)*M^2 := by
  let C := (N+1).choose m
  let D := (N-1).choose m
  calc
    _ ≤ 8*(k+1)*(k+2)*L*(C*ways (T+2) (b-2))*J*Recovery.mass T b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    _ = 8*(k+1)*(k+2)*L*C*J*((T+1)*(T+2)*ways (T+2) (b-2))*ways T b := by
      unfold Recovery.mass
      ring
    _ ≤ FixedRate.cost T*D^2*(b*(b-1)*ways T b)*ways T b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (left_bound hq hn hk ht hv hl) (right_shift T hb).le)
    _ = FixedRate.cost T*b*(b-1)*(D*ways T b)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)

end Patterns.Weighted.FixedRate
