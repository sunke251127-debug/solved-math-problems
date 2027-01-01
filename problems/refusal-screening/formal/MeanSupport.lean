import MeanCell
import MeanPairs

namespace Screening.TreeMean
open Screening.TreeTests Finset
open scoped Classical

theorem support {n N D w k : ℕ} (wn : w ≤ n) (kn : k ≤ N)
    (cover : D ≤ k*2^w) (info : 2*D ≤ 2^N)
    (neg : 2*D ≤ k*2^w+2^(N-k)) (sign : ∀ v : ℕ, 2^v < 2*D → k+2*v ≤ 2*N) :
    D*(n+2*2^(n-w)+1) ≤ D*N+2^n*(2^(n-w)+1) := by
  by_cases small : N ≤ n
  · exact short_cell small info
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ N by omega)
  have eq : (2:ℕ)^(n-w)*2^w=2^n := by rw [← Nat.pow_add,Nat.sub_add_cancel wn]
  have h : D*(2*2^(n-w)+1) ≤ D*t+2^n*(2^(n-w)+1) := by
    rw [← eq]
    by_cases u : k ≤ t
    · exact below_line (cover.trans (Nat.mul_le_mul_right _ u))
    apply long_cell (k:=k) cover
    · have v := Nat.mul_le_mul_right (2^(k-t)) neg
      rw [Nat.add_mul,← Nat.pow_add,show n+t-k+(k-t)=n by omega] at v
      rwa [eq]
    · rw [eq]
      intro p
      have j := sign n p
      omega
    rw [eq]
    intro p
    have v := sign (n+1) (by rw [Nat.pow_succ]; omega)
    omega
  linarith only [h]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w n : ℕ}
  {A : Finset (Test ι)} {U : Finset (ι → Bool)}

theorem paired_line (ok : knows A U) (b : legal A (2*Fintype.card ι+2+w)) (wn : w ≤ n) :
    U.card*(n+2*2^(n-w)+1) ≤ U.card*A.card+2^n*(2^(n-w)+1) := by
  obtain ⟨k,kn,c,i,a,p⟩ := pair_stats ok b
  exact support wn kn c i a p

theorem spare_bits {D N n : ℕ} (h : D ≤ 2^N) :
    2*D*n ≤ 2*D*N + 2^n := by
  by_cases g : n ≤ N
  · exact (Nat.mul_le_mul_left _ g).trans (Nat.le_add_right _ _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have s : 2*d ≤ 2^d := by
    have f := pay_delta 1 (d-1) (by decide)
    rw [one_mul] at f
    conv => rhs; rw [show d=d-1+1 by omega,Nat.pow_succ]
    omega
  have v := Nat.mul_le_mul h s
  rw [Nat.pow_add]
  linarith only [v]

end Screening.TreeMean
