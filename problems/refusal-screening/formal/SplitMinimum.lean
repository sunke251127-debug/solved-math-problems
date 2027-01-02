import SplitFilled

/-! The prescribed-cover estimate when the given cover is minimum. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}
variable {m : Finset α → ℕ}

theorem minimum_bound [Fintype α] (h : Covered E T m (T.card+s))
    (q : Minimum E T) (ht : 80 ≤ T.card) (hs : T.card ≤ 2*s) :
    Score E T m ≤ target T.card s ∧
      (Score E T m = target T.card s → Optimum E T m s) := by
  obtain ⟨C,w,bud⟩ := choose_tests h
  have tp : 0 < T.card := by omega
  have top : T.card+1 ≤ 2*target T.card s := by unfold target value; omega
  let z := margin E T m (target T.card s) (fraction T E C)
  have pos (e) (p : e ∈ E) : 0 ≤ z e := (edge_margin h q w bud ht hs p).1
  obtain ⟨u,eq⟩ := finish h.shape q.sub tp _ _ top (fraction T E C)
    (sum_fraction h.shape w tp) (sum_nonneg pos)
  refine ⟨u,fun hEq => ?_⟩
  have zero : ∑ e ∈ E, z e = 0 := eq hEq.symm
  have f : Filled E T := by
    intro a am
    obtain ⟨e,p,b⟩ := mem_biUnion.mp am
    have a0 : z e ≤ ∑ f ∈ E, z f := single_le_sum pos p
    rw [zero] at a0
    exact (edge_margin h q w bud ht hs p).2 (le_antisymm a0 (pos e p)) a b
  obtain ⟨x,xt⟩ := card_pos.mp tp
  obtain ⟨y,yp,yt⟩ := fresh h.shape q xt
  have sub : y ∈ supp E := mem_biUnion.mpr ⟨_,adjacent.mp yp,by simp⟩
  exact filled_exact h q.sub (by omega) (by omega) f
    (card_pos.mpr ⟨y,mem_sdiff.mpr ⟨sub,yt⟩⟩) hEq.ge

end Screening.Split.Ordering
