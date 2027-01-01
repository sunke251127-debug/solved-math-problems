import MeanFibre
import MeanSum

namespace Screening.TreeMean
open Screening.TreeTests Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Finset (Test ι)}
  {w n : ℕ}

theorem half_words (e : A.filter detects ≠ ∅) :
    ∃ G : Finset (A → Bool), 2*G.card ≤ Fintype.card (A → Bool) ∧
      ∀ p, p ∉ G → (paired A p).card=0 := by
  obtain ⟨D,hD⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨hd,u⟩ := mem_filter.mp hD
  let i : A := ⟨D,hd⟩
  let G := (univ : Finset (A → Bool)).filter (fun p => p i=false)
  refine ⟨G,?_,?_⟩
  · let f : (A → Bool) → (A → Bool) := fun p j => !(p j)
    have g : G.card ≤ (univ \ G).card := by
      apply card_le_card_of_injOn f
      · intro p hp
        have l : p i=false := (mem_filter.mp hp).2
        exact mem_sdiff.mpr ⟨mem_univ _,by simp [G,f,l]⟩
      intro p _ q _ eq
      funext j
      simpa [f] using congrFun eq j
    rw [card_sdiff_of_subset (subset_univ G),card_univ] at g
    omega
  intro p hp
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨g,v⟩ := mem_filter.mp hx
  have h := clear_answers g false i u
  apply hp
  exact mem_filter.mpr ⟨mem_univ _,by rw [← v]; simp [word,h]⟩

theorem spare_count (a : legal A (2*Fintype.card ι+2+w))
    (e : A.card+n=Fintype.card ι) (h : w<n) :
    2*(∑ p, ((fibre A p).card-2*(paired A p).card)) ≤ Fintype.card (A → Bool)*2^n := by
  have le := card_le_card (filter_subset detects A)
  have f := footprint a
  have j := card_image_le (f:=Prod.fst) (s:=(A.filter detects).biUnion positives)
  have b : (clean A).card + A.card*2^w ≥ 2^(Fintype.card ι) := by
    unfold clean
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_bool]
    have g := Nat.mul_le_mul_right (2^w) le
    omega
  have r := spare_bits (D:=1) (N:=0) (n:=A.card) (by decide)
  have u : 2*A.card ≤ 2^A.card := by omega
  have d : 4*(A.card*2^w) ≤ 2^Fintype.card ι := by
    have v := Nat.mul_le_mul u (Nat.pow_le_pow_right (by decide : 0<2)
      (show w+1 ≤ n from h))
    rw [Nat.pow_succ,← Nat.pow_add,e] at v
    linarith only [v]
  rw [sum_tsub_distrib univ (f:=fun p => (fibre A p).card) (g:=fun p => 2*(paired A p).card) (fun p _ => inner_count (A:=A) p),sum_cells,
      ← mul_sum,sum_paired,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      ← Nat.pow_add,e,Nat.pow_succ]
  omega

end Screening.TreeMean
