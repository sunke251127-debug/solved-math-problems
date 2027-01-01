import MeanMixed
import MeanSpill

/- Sum over states, not a maximum over answer strings. The parameter q
   only asks for some finite worst-case bound on the given strategy.
   The lower bound on the sum is independent of q. -/
namespace Screening.TreeMean
open Screening.TreeTests Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Finset (Test ι)}
  {B : (A → Bool) → Finset (Test ι)} {w q n j : ℕ}

noncomputable def total (A : Finset (Test ι)) (B : (A → Bool) → Finset (Test ι)) :=
    ∑ z : State ι, (A.card + (B (word A z)).card)

theorem by_fibre (A : Finset (Test ι)) (B : (A → Bool) → Finset (Test ι)) :
    total A B = 2^(Fintype.card ι+1)*A.card + ∑ p, (fibre A p).card*(B p).card := by
  have g := Finset.sum_fiberwise' univ (word A) (fun p => (B p).card)
  unfold total fibre
  rw [sum_add_distrib,← g,sum_const,card_univ,state_count,Nat.nsmul_eq_mul]
  simp

theorem final_mean (e : A.card+n=Fintype.card ι)
    (a : two A B (2*Fintype.card ι+2+w) q) :
    (∑ p, (fibre A p).card)*(n+2^(n-w)) ≤ ∑ p, (fibre A p).card*(B p).card := by
  by_cases h : w<n
  · have l := fun p => paired_line (knows_pairs a p) (a.2.1 p).1 h.le
    by_cases v : A.filter detects = ∅
    · exact mean_pure (split_total e) (pristine v) l
    obtain ⟨G,r,d⟩ := half_words v
    exact (mean_mixed r (split_total e) inner_count (cell_size a) (spare_count a.1 e h) d l).le
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ w),pow_zero]
  exact mean_information (split_total e) (cell_size a)

theorem uniform_lower (hj : j ≤ Fintype.card ι) (jA : A.card ≤ j)
    (a : two A B (2*Fintype.card ι+2+w) q) :
    2^(Fintype.card ι+1)*(Fintype.card ι+2^(Fintype.card ι-w-j)) ≤ total A B := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (jA.trans hj)
  have h := final_mean e.symm a
  rw [sum_cells] at h
  rw [by_fibre]
  have v := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : Fintype.card ι-w-j ≤ n-w)
  have z := Nat.mul_le_mul_left (2^(Fintype.card ι+1))
    (show Fintype.card ι+2^(Fintype.card ι-w-j) ≤ A.card+(n+2^(n-w)) by omega)
  rw [Nat.mul_add _ A.card] at z
  exact z.trans (Nat.add_le_add_left h _)

/-- A strategy below the information plateau must spend the entire first
    allowance, and no first-round question may depend on the last bit. -/
theorem first_independent (hard : w+j < Fintype.card ι) (jA : A.card ≤ j)
    (a : two A B (2*Fintype.card ι+2+w) q)
    (cheap : total A B ≤ 2^(Fintype.card ι+1)*(Fintype.card ι+2^(Fintype.card ι-w-j))) :
    A.card=j ∧ A.filter detects=∅ := by
  have r : A.card=j := by
    have g := (uniform_lower (show A.card ≤ Fintype.card ι by omega) le_rfl a).trans cheap
    have d := Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide))
    have f := to_power _ _ (Nat.le_of_add_le_add_left d)
    omega
  refine ⟨r,?_⟩
  by_contra v
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show A.card ≤ Fintype.card ι by omega)
  have h : w<n := by omega
  have l := fun p => paired_line (knows_pairs a p) (a.2.1 p).1 h.le
  obtain ⟨G,k,d⟩ := half_words v
  have g := mean_mixed k (split_total e.symm) inner_count (cell_size a) (spare_count a.1 e.symm h) d l
  rw [sum_cells] at g
  have u : Fintype.card ι+2^(Fintype.card ι-w-j)=A.card+(n+2^(n-w)) := by
    rw [show Fintype.card ι-w-j=n-w by omega]
    omega
  rw [by_fibre,u,Nat.mul_add _ A.card] at cheap
  exact g.not_ge (Nat.le_of_add_le_add_left cheap)

theorem total_upper {b : ℕ} (a : two A B b q) :
    total A B ≤ 2^(Fintype.card ι+1)*q := by
  have g := sum_le_sum (s:=(univ : Finset (State ι))) (fun z _ => (a.2.1 (word A z)).2)
  rw [sum_const,card_univ,state_count,Nat.nsmul_eq_mul] at g
  exact g

theorem mean_exact (hj : j ≤ Fintype.card ι) (w : ℕ) :
    let b := 2*Fintype.card ι+2+w
    let r := Fintype.card ι+2^(Fintype.card ι-w-j)
    let price := 2^(Fintype.card ι+1)*r
    (∃ A : Finset (Test ι), ∃ B : (A → Bool) → Finset (Test ι),
        A.card=j ∧ two A B b r ∧ total A B=price) ∧
    ∀ {A : Finset (Test ι)} {B : (A → Bool) → Finset (Test ι)} {q : ℕ},
        A.card ≤ j → two A B b q → price ≤ total A B := by
  dsimp only
  obtain ⟨A,B,v,g⟩ := (batch_exact hj w).1
  exact ⟨⟨A,B,v,g,Nat.le_antisymm (total_upper g) (uniform_lower hj v.le g)⟩,
    fun h a => uniform_lower hj h a⟩

end Screening.TreeMean
