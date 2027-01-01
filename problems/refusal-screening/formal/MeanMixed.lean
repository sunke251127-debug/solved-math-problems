import MeanSum

namespace Screening.TreeMean
open Screening.TreeTests Finset

theorem mixed_step {c d n N H W : ℕ}
    (inner : 2*d ≤ c)
    (size : c ≤ 2^N)
    (l : d*(n+2*H+1) ≤ d*N+W) :
    2*c*(n+2*H+1) ≤ 2*(c*N)+4*W+2^n+2*(c-2*d)*(2*H+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le inner
  rw [Nat.add_sub_cancel_left]
  have g := spare_bits (n:=n) (show r ≤ 2^N by omega)
  linarith only [g,l]

theorem strict_spare {D N n : ℕ} (h : D < 2^N) :
    2*D*n < 2*D*N + 2^n := by
  by_cases g : n ≤ N
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ g)
      (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have s : 2*d ≤ 2^d := by
    have f := pay_delta 1 (d-1) (by decide)
    rw [one_mul] at f
    conv => rhs; rw [show d=d-1+1 by omega,Nat.pow_succ]
    omega
  have v := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (show 0<2*d by omega))
    (Nat.mul_le_mul_left _ s)
  rw [Nat.pow_add]
  linarith only [v]

theorem strict_step {c d n N H W : ℕ}
    (inner : 2*d ≤ c)
    (size : c ≤ 2^N)
    (l : d*(n+2*H+1) ≤ d*N+W) (p : 0<d) :
    2*c*(n+2*H+1) < 2*(c*N)+4*W+2^n+2*(c-2*d)*(2*H+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le inner
  rw [Nat.add_sub_cancel_left]
  have g := strict_spare (n:=n) (show r < 2^N by omega)
  linarith only [g,l]

variable {P : Type} [Fintype P] [Nonempty P] [DecidableEq P] {n H : ℕ} {C D N : P → ℕ}

theorem mean_mixed {G : Finset P}
    (half : 2*G.card ≤ Fintype.card P)
    (size : ∑ p, C p = Fintype.card P*(2*2^n))
    (inner : ∀ p, 2*D p ≤ C p)
    (info : ∀ p, C p ≤ 2^N p)
    (few : 2*(∑ p, (C p-2*D p)) ≤ Fintype.card P*2^n)
    (clean : ∀ p, p ∉ G → D p=0)
    (line : ∀ p, D p*(n+2*H+1) ≤ D p*N p+2^n*(H+1)) :
    (∑ p, C p)*(n+H) < ∑ p, C p*N p := by
  let W := fun p : P => if p ∈ G then 2^n*(H+1) else 0
  have w : ∀ p, D p*(n+2*H+1) ≤ D p*N p+W p := by
    intro p
    by_cases h : p ∈ G
    · simpa [W,h] using line p
    simp [clean p h]
  have nonempty : ∃ p, 0<D p := by
    by_contra no
    have z : ∀ p, D p=0 := fun p => Nat.eq_zero_of_not_pos (fun h => no ⟨p,h⟩)
    simp only [z,Nat.mul_zero,Nat.sub_zero,size] at few
    have u : 0<Fintype.card P*2^n := Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by decide))
    linarith only [u,few]
  obtain ⟨p,hp⟩ := nonempty
  have total := sum_lt_sum (s:=univ) (fun r _ => mixed_step (inner r) (info r) (w r))
    ⟨p,mem_univ _,strict_step (inner p) (info p) (w p) hp⟩
  have cost : ∑ p, W p = G.card*(2^n*(H+1)) := by
    unfold W
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul,cost] at total
  have h := Nat.mul_le_mul_right (2^n*(H+1)) half
  have j := Nat.mul_le_mul_right (2*H+1) few
  rw [size] at total ⊢
  linarith only [total,h,j]

end Screening.TreeMean
