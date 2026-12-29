import Prices

/-! A modulus sixteen restriction on the cost ledger. Two boundary cases still require a geometric argument. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k : ℕ}

def PairOrder (k : ℕ) : Prop :=
  k%16=2 ∨ k%16=3 ∨ k%16=4 ∨ k%16=5 ∨ k%16=6 ∨ k%16=13 ∨ k%16=14

private theorem ledger0 {n f s a b c d u v w : ℕ}
    (m : f%4+s%4+a%4+b%4+c%4+d%4+u%4+v%4+w%4=1)
    (x : Options n 0 f s a b c d u v w) :
    n%4=0 := by
  rw [Options] at x
  rcases x with ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  omega

private theorem ledger1 {n f s a b c d u v w : ℕ}
    (m : f%4+s%4+a%4+b%4+c%4+d%4+u%4+v%4+w%4=1)
    (x : Options n 1 f s a b c d u v w) :
    n%4=0 ∨ (n%4=2 ∧ f%4=1) := by
  rw [Options] at x
  rcases x with ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    omega

private theorem ledger2 {n f s a b c d u v w : ℕ}
    (m : f%4+s%4+a%4+b%4+c%4+d%4+u%4+v%4+w%4=1)
    (x : Options n 2 f s a b c d u v w) :
    n%4=0 ∨ n%4=2 ∨ (n%4=3 ∧ a%4=1) := by
  rw [Options] at x
  rcases x with ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    omega

private theorem ledger3 {n f s a b c d u v w : ℕ}
    (m : f%4+s%4+a%4+b%4+c%4+d%4+u%4+v%4+w%4=1)
    (x : Options n 3 f s a b c d u v w) :
    n%4=0 ∨ n%4=2 ∨ n%4=3 := by
  rw [Options] at x
  rcases x with ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨l,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    omega

theorem order_ledger {f s a b c d u v w : ℕ} (hk : 3≤k)
    (m : f%4+s%4+a%4+b%4+c%4+d%4+u%4+v%4+w%4=1)
    (x : Options ((k-3)/4) ((k-3)%4) f s a b c d u v w) :
    PairOrder k ∨ (k%16=1 ∧ a%4=1) ∨ (k%16=12 ∧ f%4=1) := by
  have h : (k-3)%4=0 ∨ (k-3)%4=1 ∨ (k-3)%4=2 ∨ (k-3)%4=3 := by omega
  unfold PairOrder
  rcases h with t|t|t|t <;> rw [t] at x
  · have := ledger0 m x
    omega
  · have := ledger1 m x
    omega
  · have := ledger2 m x
    omega
  have := ledger3 m x
  omega

end Hex.Honey
