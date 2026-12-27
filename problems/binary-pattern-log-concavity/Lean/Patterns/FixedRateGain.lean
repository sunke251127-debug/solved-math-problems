import Patterns.FixedRateStarts

/-!
# The estimate for each possible slack

In the second remainder b≥3 and the new initial bounds
propagate first in b and then in T. In the first remainder
there is no factor T−3, so Recovery.positive suffices.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

variable {N b T p v : ℕ}

theorem start_all (hn : 4 ≤ N) (hb : 3 ≤ b) :
    gain N*(N+3)*(2*N-1-3)*Recovery.weight false b <
      4*Recovery.cost N*Recovery.mass (2*N-1) b := by
  rcases (by omega : b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|hb'
  · rcases eq_or_lt_of_le hn with h|h
    · subst N
      decide
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ N)
    exact start3 x
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact start4 x
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact propagate (by change 6 ≤ 2*(4+x)-1; omega) (start5 x) hb'

theorem gain_all (hn : 4 ≤ N) (hb : 3 ≤ b) (ht : 2*N-1 ≤ T) :
    gain N*(N+3)*(T-3)*Recovery.weight false b <
      4*Recovery.cost N*Recovery.mass T b := by
  induction T, ht using Nat.le_induction with
  | base => exact start_all hn hb
  | succ T ht ih =>
    apply cancel_right (d:=T-3)
    calc
      _ = gain N*(N+3)*(T-3)*Recovery.weight false b*(T+1-3) := by ring
      _ < 4*Recovery.cost N*Recovery.mass T b*(T+1-3) :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = 4*Recovery.cost N*((T+1-3)*Recovery.mass T b) := by ring
      _ ≤ 4*Recovery.cost N*((T-3)*Recovery.mass (T+1) b) :=
        Nat.mul_le_mul_left _ (step_T (by omega) b)
      _ = _ := by ring

theorem spare_factor (hn : 4 ≤ N) (hb : 2 ≤ b) (ht : 2*N-1 ≤ T) :
    (N+3)*(b+4)^2 ≤ (T-3)*((b+3)^2*(b+5)) := by
  have hh : (b+4)^2 ≤ 2*(b+3)^2 := by
    apply le_of_lt
    apply Recovery.gap (b^2+4*b+2) (by positivity)
    ring
  calc
    _ ≤ (N+3)*(2*(b+3)^2) := Nat.mul_le_mul_left _ hh
    _ = 2*(N+3)*(b+3)^2 := by ring
    _ ≤ (T-3)*7*(b+3)^2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (T-3)*(b+5)*(b+3)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem remainders (hp : 6 ≤ p) (hn : 4 ≤ N) (ht : 2*N-1 ≤ T)
    (hs : v ≤ 1) (hb : b=p-4+v) :
    gain N*(N+3)*(ways (T-4) v*p^2)*b*(b-1) < 4*Recovery.cost N*Recovery.mass T b := by
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · have h₀ : ways (T-4) 0 = 1 := by simp [ways]
    rw [h₀,one_mul,show p=b+4 by omega]
    have hw := spare_factor hn (by omega : 2 ≤ b) ht
    calc
      _ = gain N*((N+3)*(b+4)^2)*b*(b-1) := by ring
      _ ≤ gain N*((T-3)*((b+3)^2*(b+5)))*b*(b-1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
      _ = gain N*(T-3)*Recovery.weight true b := by rw [weight_more]; ring
      _ < _ := Recovery.positive hn (by omega) ht
  rw [ways,Nat.choose_succ_self_right,show T-4+1=T-3 by omega,show p=b+3 by omega]
  calc
    _ = gain N*(N+3)*(T-3)*Recovery.weight false b := by rw [weight_flat]; ring
    _ < _ := gain_all hn (by omega) ht

end Patterns.Weighted.FixedRate
