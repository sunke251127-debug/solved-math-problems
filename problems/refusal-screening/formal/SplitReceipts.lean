import SplitInterior
import SplitExterior

/-! The row costs leave a sum indexed only by missing pairs. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def receipt (r : Rates) (E : Fam α) (T : Finset α) (s : ℕ) (i j : α) : ℚ :=
  if j ∈ nbr E i then 0 else
    line r T.card s (row E T i).card (diff E T i j) (diff E T j i)
      (level E T i j) (crossings E T i j)
      + subsidy E T j i - subsidy E T i j

theorem row_pos (c : PairCover E T) (minT : Minimum E T) (it : i ∈ T) :
    1 ≤ (row E T i).card := by
  by_contra! z
  have sm : Meets E (T.erase i) := by
    intro e em
    obtain ⟨j,jt,je⟩ := (c _ em).2
    by_cases a : j=i
    · subst j
      obtain ⟨k,_,rfl⟩ := pair_at c em je
      have kt : k ∈ T := by
        by_contra n
        have m : k ∈ row E T i := mem_sdiff.mpr ⟨adjacent.mpr em,n⟩
        exact z.not_ge (card_pos.mpr ⟨k,m⟩)
      exact ⟨k,by simp,mem_erase.mpr ⟨(distinct c em).symm,kt⟩⟩
    · exact ⟨j,je,mem_erase.mpr ⟨a,jt⟩⟩
  exact (card_erase_lt_of_mem it).not_ge (minT.2 _ sm)

theorem on_row {r : Rates} (c : PairCover E T) (w : Tests E C) (ht : 4 ≤ T.card)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s)
    (minT : Minimum E T) (it : i ∈ T) (p : Prices r T.card s) :
    tally E T m i + 2*((supp E \ T).card:ℚ)/T.card ≤
    2*curve T.card (s+2) (best T.card s) + ∑ j ∈ T.erase i, receipt r E T s i j := by
  have pos := row_pos c minT it
  have h := p.fits _ pos
  have outer := ext_full c w bud minT it pos h
  have inner := interior c w ht bud h
  have support := support_credit c i
  have sz : ((absent E T i).card:ℚ)+(inside E T i).card+1 = T.card := by
    unfold inside
    exact_mod_cast missing_in c it
  have dis : Disjoint (inside E T i) (absent E T i) :=
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).1)
  have debit := h.2.2.2.2.2
  have z : (∑ j ∈ inside E T i, receipt r E T s i j) = 0 :=
    sum_eq_zero fun j jm => if_pos (mem_inter.mp jm).1
  have absent_terms (j : α) (jm : j ∈ absent E T i) :
      receipt r E T s i j =
        line r T.card s (row E T i).card (diff E T i j) (diff E T j i)
          (level E T i j) (crossings E T i j)
          + subsidy E T j i - subsidy E T i j := if_neg (mem_sdiff.mp jm).2
  rw [partition c i,sum_union dis] at support
  rw [partition c i,sum_union dis,z,zero_add,sum_congr rfl absent_terms]
  dsimp only at inner outer
  unfold tally line plain
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at outer ⊢
  unfold width at support outer inner
  unfold curve at debit ⊢
  linear_combination support + inner + outer + debit +
    (s+2-((row E T i).card:ℚ)+r.l (row E T i).card)*sz

theorem total {r : Rates} (h : Covered E T m (T.card+s)) (ht : 4 ≤ T.card)
    (minT : Minimum E T) (hs : 1 ≤ s) (p : Prices r T.card s) :
    4*((Score E T m:ℚ)-target T.card s) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i, (receipt r E T s i j + receipt r E T s j i) := by
  obtain ⟨C,w,bud⟩ := choose_tests h
  have z := sum_le_sum (s:=T) fun i it => on_row h.shape w ht bud minT it p
  rw [sum_add_distrib,twice h.shape,sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,
    nsmul_eq_mul] at z
  have nq : 0 < (T.card:ℚ) := by exact_mod_cast (by omega : 0 < T.card)
  rw [mul_div_cancel₀ _ nq.ne'] at z
  simp_rw [sum_add_distrib]
  rw [flip T (receipt r E T s)]
  unfold Score
  push_cast
  linarith only [z,total_max (show 3 ≤ T.card by omega) hs]

end Screening.Split.Direct
