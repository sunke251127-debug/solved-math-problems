import SplitTally

/-! The large-slack graph theorem for an arbitrary prescribed cover. -/
namespace Screening.Split.Wide
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem flip (T : Finset α) (f : α → α → ℚ) :
    (∑ i ∈ T, ∑ j ∈ T.erase i, f j i) = ∑ i ∈ T, ∑ j ∈ T.erase i, f i j := by
  calc
    _ = ∑ i ∈ T, ((∑ j ∈ T, f j i) - f i i) :=
      sum_congr rfl fun i it => by rw [← add_sum_erase _ _ it]; ring
    _ = ∑ i ∈ T, ((∑ j ∈ T, f i j) - f i i) := by
      rw [sum_sub_distrib,sum_comm,sum_sub_distrib]
    _ = _ := sum_congr rfl fun i it => by rw [← add_sum_erase T (fun j => f i j) it]; ring

theorem unit (c : PairCover E T) (ht : 4 ≤ T.card)
    (hs : 7*T.card ≤ 4*(s+2)) (it : i ∈ T) (jt : j ∈ T.erase i) :
    let z := ticket E T s i j + ticket E T s j i
    z ≤ 0 ∧ (z=0 → {i,j} ∈ E ∧ row E T j ⊆ row E T i ∧ debit E T s i=0) := by
  dsimp only
  have ha : T.card ≤ 2*s := by omega
  by_cases n : j ∈ nbr E i
  · have a := present ht ha n
    have b := present ht ha (adjacency.mp n)
    refine ⟨add_nonpos a.1 b.1,fun z => ?_⟩
    have pos : 0 ≤ ticket E T s i j := by linarith only [b.left,z]
    have sub := a.2 pos
    have u : diff E T j i = 0 := by rw [diff,sdiff_eq_empty_iff_subset.mpr sub];simp
    refine ⟨adjacent.mp n,sub,le_antisymm (nonpos ht ha E i) ?_⟩
    simpa [ticket,adj,n,u] using pos
  · have less := absent_strict c ht hs it (mem_erase.mp jt).2 (mem_sdiff.mpr ⟨jt,n⟩)
    exact ⟨less.le,fun z => (less.ne z).elim⟩

theorem double (h : Covered E T m (T.card+s)) (ht : 4 ≤ T.card)
    (hs : 7*T.card ≤ 4*(s+2)) :
    4*((Score E T m:ℚ)-target T.card s) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i, (ticket E T s i j+ticket E T s j i) := by
  simp_rw [sum_add_distrib]
  rw [flip T (ticket E T s)]
  linarith only [total_ticket h ht (show 1 ≤ s by omega)]

theorem other (ht : 4 ≤ T.card) (it : i ∈ T) : ∃ j, j ∈ T.erase i := by
  have e := card_erase_add_one it
  exact card_pos.mp (by omega)

theorem extra (ht : 4 ≤ T.card) (hs : T.card ≤ 2*s)
    (z : debit E T s i = 0) : 1 ≤ (supp E \ T).card := by
  have tq : (4:ℚ) ≤ T.card := by exact_mod_cast ht
  have ha : (T.card:ℚ) ≤ 2*s := by exact_mod_cast hs
  have ip : 0 < 1/(T.card:ℚ) := by positivity
  have low : curve T.card (s+2) 0 < curve T.card (s+2) 1 := by
    unfold curve
    rw [zero_div]
    linarith
  have high := maximum ht hs 1
  rw [Nat.cast_one] at high
  have sub : row E T i ⊆ supp E \ T :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  by_contra b
  have e : width E T i = 0 := by
    have v := card_le_card sub
    rw [width,show (row E T i).card=0 by omega,Nat.cast_zero]
  rw [debit,e,div_eq_zero_iff] at z
  rcases z with a|a <;> linarith

theorem shape (c : PairCover E T) (ht : 4 ≤ T.card)
    (all : ∀ i ∈ T, ∀ j ∈ T.erase i, {i,j} ∈ E ∧ row E T j ⊆ row E T i) :
    T ⊆ supp E ∧ Filled E T := by
  constructor
  · intro i it
    obtain ⟨j,m⟩ := other ht it
    exact mem_biUnion.mpr ⟨_,(all _ it _ m).1,by simp⟩
  · intro x xm
    apply card_eq_zero.mpr
    apply sdiff_eq_empty_iff_subset.mpr
    intro i im
    obtain ⟨n,it⟩ := mem_erase.mp im
    apply adjacency.mpr
    by_cases xt : x ∈ T
    · exact adjacent.mpr (all _ it _ (mem_erase.mpr ⟨n.symm,xt⟩)).1
    obtain ⟨e,em,xe⟩ := mem_biUnion.mp xm
    obtain ⟨j,_,rfl⟩ := pair_at c em xe
    have z := adjacency.mp (adjacent.mpr em)
    by_cases eq : j=i
    · exact eq ▸ z
    have jt : j ∈ T.erase i := mem_erase.mpr ⟨eq,other_side c em xt⟩
    exact (mem_sdiff.mp ((all _ it _ jt).2 (mem_sdiff.mpr ⟨z,xt⟩))).1

theorem prescribed (h : Covered E T m (T.card+s)) (ht : 4 ≤ T.card)
    (hs : 7*T.card ≤ 4*(s+2)) :
    Score E T m ≤ target T.card s ∧
    (Score E T m = target T.card s → Optimum E T m s) := by
  let u := fun i j => ticket E T s i j + ticket E T s j i
  have ne (i : α) (it : i ∈ T) (j : α) (jm : j ∈ T.erase i) : u i j ≤ 0 :=
    (unit h.shape ht hs it jm).1
  have m0 (i : α) (it : i ∈ T) : ∑ j ∈ T.erase i, u i j ≤ 0 :=
    sum_nonpos (ne i it)
  have z := double h ht hs
  have a : (∑ i ∈ T, ∑ j ∈ T.erase i, u i j) ≤ 0 := sum_nonpos m0
  change 4*((Score E T m:ℚ)-target T.card s) ≤ ∑ i ∈ T, ∑ j ∈ T.erase i, u i j at z
  refine ⟨?_,fun eq => ?_⟩
  · exact_mod_cast (by linarith only [a,z] : (Score E T m:ℚ) ≤ target T.card s)
  rw [eq] at z
  have tot : (∑ i ∈ T, ∑ j ∈ T.erase i, u i j) = 0 := by linarith only [a,z]
  have all (i : α) (it : i ∈ T) (j : α) (jm : j ∈ T.erase i) :=
    (unit h.shape ht hs it jm).2
      ((sum_eq_zero_iff_of_nonpos (ne i it)).mp
        ((sum_eq_zero_iff_of_nonpos m0).mp tot i it) j jm)
  obtain ⟨sub,f⟩ := shape h.shape ht
    (fun i it j jm => ⟨(all i it j jm).1,(all i it j jm).2.1⟩)
  obtain ⟨i,it⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j,jm⟩ := other ht it
  have b := extra ht (show T.card ≤ 2*s by omega) (all i it j jm).2.2
  exact filled_exact h sub (by omega) (by omega) f b eq.ge

end Screening.Split.Wide
