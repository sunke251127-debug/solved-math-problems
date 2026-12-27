import Patterns.RecoveryInitial

/-!
# Every T and b by two integer inductions

At T≥7 the factor T-3 grows no faster than the product of
the next two integers. The binomial weight is nondecreasing.
The other induction starts at b=5.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

variable {N T b p j v : ℕ}

theorem small_T (hn : 4 ≤ N) (hb : 2 ≤ b) :
    gain N*(2*N-1-3)*weight true b < 4*cost N*mass (2*N-1) b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases (by omega : b=2 ∨ b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|rfl|h
  · exact initial2 x
  · exact initial3 x
  · exact initial4 x
  exact propagate (by change 7 ≤ 2*(4+x)-1; omega) (initial5 x) h

theorem step_T (ht : 7 ≤ T) (b : ℕ) :
    (T+1-3)*mass T b ≤ (T-3)*mass (T+1) b := by
  have hh : (T+1-3)*(T+1) ≤ (T-3)*(T+3) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 7+x+1-3=5+x by omega,show 7+x-3=4+x by omega]
    calc
      _ ≤ (5+x)*(7+x+1)+x := Nat.le_add_right _ _
      _ = _ := by ring
  calc
    _ = (T+1-3)*(T+1)*(T+2)*ways T b := by unfold mass; ring
    _ ≤ (T-3)*(T+3)*(T+2)*ways (T+1) b :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hh) (ways_mono _ _)
    _ = _ := by unfold mass; ring

theorem positive (hn : 4 ≤ N) (hb : 2 ≤ b) (ht : 2*N-1 ≤ T) :
    gain N*(T-3)*weight true b < 4*cost N*mass T b := by
  induction T, ht using Nat.le_induction with
  | base => exact small_T hn hb
  | succ T ht ih =>
    have h : 7 ≤ T := by omega
    apply cancel_right (d:=T-3)
    calc
      _ = gain N*(T-3)*weight true b*(T+1-3) := by ring
      _ < 4*cost N*mass T b*(T+1-3) := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = 4*cost N*((T+1-3)*mass T b) := by ring
      _ ≤ 4*cost N*((T-3)*mass (T+1) b) := Nat.mul_le_mul_left _ (step_T h b)
      _ = _ := by ring

theorem shift_weight (ht : 7 ≤ T) (hb : 2 ≤ b) (hs : v ≤ 1)
    (he : b=p-4+v) (hp : 5 ≤ p) (ha : j ≤ p) :
    ways (T-4) v*((j+2)*p^2) ≤ (T-3)*((b+3)^2*(b+5)) := by
  rcases (by omega : v=0 ∨ v=1) with hv|hv
  · have hu : (b+6)*(b+4)^2 ≤ 2*((b+3)^2*(b+5)) := by
      apply le_of_lt
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
      apply gap (62+x*(58+x*(14+x))) (by positivity)
      ring
    rw [hv,ways,Nat.add_zero,Nat.choose_self,one_mul]
    calc
      _ ≤ (b+6)*(b+4)^2 := Nat.mul_le_mul (by omega) (by rw [show p=b+4 by omega])
      _ ≤ _ := hu.trans (Nat.mul_le_mul_right _ (by omega))
  rw [hv,ways,Nat.choose_succ_self_right,show T-4+1=T-3 by omega]
  rw [Nat.mul_comm ((b+3)^2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
    (by rw [show p=b+3 by omega]))

end Patterns.Weighted.Recovery
