import Patterns.RecoveryInitial

/-!
# Eliminating the degree from the three tiling multiplicities

Put N=q+m. Bound the middle multiplicity below by choose (N-1) m,
which works with either boundary condition. No estimate on the
relative size of the two boundary contributions is needed.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

variable {N q m k : ℕ}

theorem slots_left (hq : 3 ≤ q) (hn : N = q+m) :
    (N-2).choose (m+1)*(m+1)*(N-1) = (N-1).choose m*(q-1)*(q-2) := by
  have h₁ := Nat.choose_succ_right_eq (N-2) m
  have h₂ := Nat.choose_mul_succ_eq (N-2) m
  rw [show N-2-m=q-2 by omega] at h₁
  rw [show N-2+1=N-1 by omega,show N-1-m=q-1 by omega] at h₂
  rw [h₁,mul_right_comm _ (q-2),h₂]

theorem slots_right (hq : 3 ≤ q) (hn : N = q+m) :
    (N+1).choose m*(q+1)*q = (N-1).choose m*N*(N+1) := by
  have h₁ := Nat.choose_mul_succ_eq N m
  have h₂ := Nat.choose_mul_succ_eq (N-1) m
  rw [show N+1-m=q+1 by omega] at h₁
  rw [show N-1+1=N by omega,show N-m=q by omega] at h₂
  rw [← h₁,mul_right_comm _ (N+1),← h₂]

theorem slots_ratios (hq : 3 ≤ q) (hn : q+1 ≤ N) :
    (q-1)*(q-2)*N*(N-1) ≤ (N-2)*(N-3)*q*(q+1) := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 3+x-1=2+x by omega,show 3+x-2=1+x by omega,
    show 3+x+1+y-1=3+x+y by omega,show 3+x+1+y-2=2+x+y by omega,
    show 3+x+1+y-3=1+x+y by omega]
  have h₁ : (2+x)*(3+x+1+y) ≤ (2+x+y)*(3+x+1) := by
    calc
      _ ≤ (2+x)*(3+x+1+y)+2*y := Nat.le_add_right _ _
      _ = _ := by ring
  have h₂ : (1+x)*(3+x+y) ≤ (1+x+y)*(3+x) := by
    calc
      _ ≤ (1+x)*(3+x+y)+2*y := Nat.le_add_right _ _
      _ = _ := by ring
  calc
    _ = (2+x)*(3+x+1+y)*((1+x)*(3+x+y)) := by ring
    _ ≤ (2+x+y)*(3+x+1)*((1+x+y)*(3+x)) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

theorem score (hm : 1 ≤ m) (hk : k ≤ N+m) :
    2*(k+1) ≤ (N+2)*(m+1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
  calc
    _ ≤ 2*(N+(1+x)+1) := Nat.mul_le_mul_left 2 (by omega)
    _ ≤ 2*(N+(1+x)+1)+N*x := Nat.le_add_right _ _
    _ = _ := by ring

theorem slots (hq : 3 ≤ q) (hm : 1 ≤ m) (hn : N = q+m) (hk : k ≤ N+m) :
    cost N*(k+1)*(N-2).choose (m+1)*(N+1).choose m ≤ gain N*((N-1).choose m)^2 := by
  let D := (N-1).choose m
  let A := (N-2).choose (m+1)
  let C := (N+1).choose m
  have hr := slots_ratios hq (show q+1 ≤ N by omega)
  have he := Nat.mul_le_mul (score hm hk) hr
  apply cancel_le (d:=(m+1)*(N-1)*(q+1)*q) (by
    have : 0 < N-1 := by omega
    positivity)
  calc
    _ = 2*(k+1)*(N-1)*(A*(m+1)*(N-1))*(C*(q+1)*q) := by
      unfold cost A C
      ring
    _ = (2*(k+1)*((q-1)*(q-2)*N*(N-1)))*(D^2*(N+1)) := by
      unfold A C D
      rw [slots_left hq hn,slots_right hq hn]
      ring
    _ ≤ ((N+2)*(m+1)*((N-2)*(N-3)*q*(q+1)))*(D^2*(N+1)) :=
      Nat.mul_le_mul_right _ he
    _ = _ := by unfold gain D; ring

end Patterns.Weighted.Recovery
