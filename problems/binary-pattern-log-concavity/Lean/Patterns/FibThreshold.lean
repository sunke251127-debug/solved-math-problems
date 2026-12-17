import Patterns.FastMatrix
import Patterns.SignWindow

/-! Exact one-way changes between adjacent original columns. -/

namespace Patterns.FibRow
open FastMatrix Conv.Differences

def Transition (K N : ℕ) : Prop :=
  (K=2 ∧ N=26) ∨ (K=4 ∧ N=77) ∨ (K=6 ∧ N=329) ∨
  (K=8 ∧ N=1690) ∨ (K=10 ∧ N=9339)

private def first (K : ℕ) := (3*(K+1)+3)/2

private def pass (K N : ℕ) : Bool :=
  let d := 2*(K+(K+1))+1
  oneTurn d (window (fun t => cross (t+first K) 2 0 K (K+1)) d) &&
    decide (0 < cross (N-1) 2 0 K (K+1)) && decide (cross N 2 0 K (K+1) < 0)

set_option maxHeartbeats 1800000 in
private theorem initial {K N : ℕ} (h : Transition K N) : pass K N=true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem switch_sign {K N : ℕ} (h : Transition K N) (n : ℕ)
    (hv : K+1 ≤ (2*n-2)/3) :
    (0 < cross n 2 0 K (K+1) ↔ n < N) ∧ (cross n 2 0 K (K+1) < 0 ↔ N ≤ n) := by
  have ht := initial h
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ht
  unfold Transition at h
  have hd := cross_degree (first K) 2 0 K (K+1) (by omega) (by omega) (by unfold first;omega)
  have h₀ : first K ≤ n := by unfold first; omega
  have h₁ : first K < N := by unfold first; omega
  have hs := hd.sign_switch ht.1.1 (N-1-first K)
    (by rw [Nat.sub_add_cancel (by omega : first K ≤ N-1)];exact ht.1.2)
    (by rw [show N-1-first K+1+first K=N by omega];exact ht.2) (n-first K)
  rw [Nat.sub_add_cancel h₀] at hs
  omega

end Patterns.FibRow
