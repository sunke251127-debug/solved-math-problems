import Patterns.RecoverySlots

/-!
# A ratio of three tiling counts including degree zero

For fixed N the ratio of the two neighboring multiplicities
to the square of the smaller central multiplicity is at most
(N−2)/(m+1). Equality is allowed at m=0.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

variable {q N m k : ℕ}

theorem slots_all (hq : 3 ≤ q) (hn : N = q+m) :
    (m+1)*(N-2).choose (m+1)*(N+1).choose m ≤ (N-2)*((N-1).choose m)^2 := by
  let D := (N-1).choose m
  let A := (N-2).choose (m+1)
  let C := (N+1).choose m
  have hr := slots_ratios hq (show q+1 ≤ N+1 by omega)
  rw [Nat.add_sub_cancel,show N+1-2=N-1 by omega,show N+1-3=N-2 by omega] at hr
  apply cancel_le (d:=(N-1)*(q+1)*q) (by
    have : 0 < N-1 := by omega
    positivity)
  calc
    _ = (A*(m+1)*(N-1))*(C*(q+1)*q) := by ring
    _ = (q-1)*(q-2)*(N+1)*N*D^2 := by
      unfold A C D
      rw [slots_left hq hn,slots_right hq hn]
      ring
    _ ≤ (N-1)*(N-2)*q*(q+1)*D^2 := Nat.mul_le_mul_right _ hr
    _ = _ := by unfold D; ring

theorem score_all (hq : 3 ≤ q) (hn : N = q+m) (hk : k ≤ N+m) :
    (k+1)*(k+2) ≤ (N+1)*(N+2)*(m+1) := by
  have he : m+1 ≤ N*N+N := by omega
  calc
    _ ≤ (N+m+1)*(N+m+2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (N+1)*(N+2)+(2*N+2)*m+(m+1)*m := by ring
    _ ≤ (N+1)*(N+2)+(2*N+2)*m+(N*N+N)*m :=
      Nat.add_le_add_left (Nat.mul_le_mul_right m he) _
    _ = _ := by ring

theorem combine (hq : 3 ≤ q) (hn : N = q+m) (hk : k ≤ N+m) :
    (k+1)*(k+2)*(N-2).choose (m+1)*(N+1).choose m ≤
      (N+1)*(N+2)*(N-2)*((N-1).choose m)^2 := by
  calc
    _ ≤ (N+1)*(N+2)*(m+1)*(N-2).choose (m+1)*(N+1).choose m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (score_all hq hn hk))
    _ = (N+1)*(N+2)*((m+1)*(N-2).choose (m+1)*(N+1).choose m) := by ring
    _ ≤ (N+1)*(N+2)*((N-2)*((N-1).choose m)^2) :=
      Nat.mul_le_mul_left _ (slots_all hq hn)
    _ = _ := by ring

end Patterns.Weighted.FixedRate
