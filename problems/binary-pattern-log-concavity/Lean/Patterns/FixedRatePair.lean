import Patterns.RecoverySlots

/-!
# Keeping both score factors in the multiplicity estimate

The positive middle degree m makes the product of the
two score factors, divided by m+1, largest at m=1.
Combine this with the same slot ratios as in Recovery.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

variable {q N m k : ℕ}

theorem score_pair (hm : 1 ≤ m) (hn : m+3 ≤ N) (hk : k ≤ N+m) :
    2*(k+1)*(k+2) ≤ (N+2)*(N+3)*(m+1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hu : 2*x+4 ≤ N*N+N := by
    have h := Nat.mul_le_mul_right N (show 1 ≤ N by omega)
    rw [one_mul] at h
    omega
  calc
    _ ≤ 2*(N+(1+x)+1)*(N+(1+x)+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = (N+2)*(N+3)*2+(4*N+10)*x+(2*x)*x := by ring
    _ = (N+2)*(N+3)*2+(4*N+6)*x+(2*x+4)*x := by ring
    _ ≤ (N+2)*(N+3)*2+(4*N+6)*x+(N*N+N)*x :=
      Nat.add_le_add_left (Nat.mul_le_mul_right x hu) _
    _ = _ := by ring

theorem slots_pair (hq : 3 ≤ q) (hm : 1 ≤ m) (hn : N = q+m) (hk : k ≤ N+m) :
    Recovery.cost N*(k+1)*(k+2)*(N-2).choose (m+1)*(N+1).choose m ≤ gain N*(N+3)*((N-1).choose m)^2 := by
  let D := (N-1).choose m
  let A := (N-2).choose (m+1)
  let C := (N+1).choose m
  have hr := slots_ratios hq (show q+1 ≤ N by omega)
  have he := Nat.mul_le_mul (score_pair hm (by omega : m+3 ≤ N) hk) hr
  apply cancel_le (d:=(m+1)*(q+1)*q) (by positivity)
  calc
    _ = 2*(k+1)*(k+2)*(N-1)*(A*(m+1)*(N-1))*(C*(q+1)*q) := by
      unfold Recovery.cost A C
      ring
    _ = (2*(k+1)*(k+2)*((q-1)*(q-2)*N*(N-1)))*(D^2*(N+1)) := by
      unfold A C D
      rw [slots_left hq hn,slots_right hq hn]
      ring
    _ ≤ ((N+2)*(N+3)*(m+1)*((N-2)*(N-3)*q*(q+1)))*(D^2*(N+1)) :=
      Nat.mul_le_mul_right _ he
    _ = _ := by unfold gain D; ring

end Patterns.Weighted.FixedRate
