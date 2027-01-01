import MeanLine

namespace Screening.TreeMean
open Screening.TreeTests

theorem short_cell {n N D H : ℕ} (p : N ≤ n) (info : 2*D ≤ 2^N) :
    D*(n+2*H+1) ≤ D*N+2^n*(H+1) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le p
  have h := Nat.mul_le_mul_left D (pay_delta (2*H+1) v (by omega))
  have e := Nat.mul_le_mul_right (2^v*(H+1)) info
  rw [Nat.pow_add]
  linarith only [e,h,Nat.zero_le (D*2^v)]

theorem long_cell {t k D H L : ℕ}
    (c : D ≤ k*L) (a : 2*D*2^(k-t) ≤ k*L*2^(k-t)+H*L)
    (polar : H*L < 2*D → k ≤ 2*t) (more : H*L < D → k+2 ≤ 2*t) :
    D*(2*H+1) ≤ D*t+(H*L)*(H+1) := by
  by_cases tiny : 2*D ≤ H*L
  · linarith only [tiny,Nat.mul_le_mul_right H tiny,Nat.zero_le (D*t)]
  by_cases low : k ≤ t
  · exact below_line (c.trans (Nat.mul_le_mul_right L low))
  have bound := polar (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ k by omega)
  have h : 1 ≤ s := by omega
  have u : s ≤ t := by omega
  rw [Nat.add_sub_cancel_left] at a
  by_cases ok : H ≤ t
  · apply below_line
    by_cases r : D ≤ H*L
    · exact r.trans (Nat.mul_le_mul_right L ok)
    have j := more (by omega)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le u
    have m : H ≤ z*2^s := by
      rw [Nat.add_comm] at ok
      exact ok.trans (pay_delta z s (by omega))
    have w := Nat.mul_le_mul_right L m
    refine Nat.le_of_mul_le_mul_right ?_ (show 0<2^s from Nat.pow_pos (by decide))
    linarith only [w,a]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ H by omega)
  have b := budget_product h u (show 1 ≤ d by omega)
  rw [Nat.pow_succ] at b
  have g := Nat.mul_le_mul_right (2*d+t+1) a
  have e := Nat.mul_le_mul_right L b
  refine Nat.le_of_mul_le_mul_right ?_ (show 0<2*2^s from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  linarith only [g,e]

end Screening.TreeMean
