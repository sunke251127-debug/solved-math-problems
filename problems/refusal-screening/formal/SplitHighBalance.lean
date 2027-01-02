import SplitHighDrop

/-! Count lost vertices and weights in the inductive step. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


variable {F : Fam α}

def toll (E F : Fam α) (m : Finset α → ℕ) :=
  (supp E \ supp F).card + ∑ e ∈ E \ F, m e

theorem toll_balance (s : F ⊆ E) (m : Finset α → ℕ) :
    toll E F m + total F m = total E m := by
  have u : supp F ⊆ supp E := by
    intro x p
    obtain ⟨e,q,w⟩ := mem_biUnion.mp p
    exact in_supp (s q) w
  have z := card_sdiff_add_card_eq_card u
  have y := sum_sdiff s (f:=m)
  unfold toll total
  omega

theorem Drop.expense (d : Drop E F) (q : Bounded E T m t c) (ht : 1 ≤ t)
    (ih : Bound α (t-1) c) (top : peak t c ≤ total E m) :
    c*t+1 ≤ toll E F m ∧ (toll E F m ≤ c*t+1 → Full F m (t-1) c) := by
  obtain ⟨R,h⟩ := d.lower q
  obtain ⟨le,eq⟩ := ih h
  have t1 := peak_rec (t-1) c
  rw [Nat.sub_add_cancel ht] at t1
  have z := toll_balance d.sub m
  exact ⟨by omega,fun r => eq (by omega)⟩

theorem has_nbr (c : PairCover E T) (m : x ∈ supp E) : (nbr E x).Nonempty := by
  obtain ⟨e,p,r⟩ := mem_biUnion.mp m
  obtain ⟨v,_,rfl⟩ := pair_at c p r
  exact ⟨v,adjacent.mpr p⟩

theorem lost_nbr (p : x ∉ supp (discard E A)) (n : x ∉ A) : nbr E x ⊆ A := by
  intro j jm
  by_contra h
  have u : Disjoint ({x,j} : Finset α) A := by simp [n,h]
  exact p (in_supp (show {x,j} ∈ discard E A from mem_filter.mpr
    ⟨adjacent.mp jm,u⟩) (by simp))

theorem star_missing (c : PairCover E T) (w : v ∈ supp E) :
    supp E \ supp (starless E v) = insert v (leaves E v) := by
  ext y
  constructor
  · intro p
    obtain ⟨r,u⟩ := mem_sdiff.mp p
    by_cases h : y=v
    · exact mem_insert.mpr (Or.inl h)
    have q := lost_nbr (show y ∉ supp (discard E {v}) from u) (by simp [h])
    obtain ⟨j,jm⟩ := has_nbr c r
    obtain rfl := mem_singleton.mp (q jm)
    have e := Subset.antisymm q (singleton_subset_iff.mpr jm)
    exact mem_insert_of_mem (mem_filter.mpr ⟨flip.mp jm,by simp [deg,e]⟩)
  · intro p
    rcases mem_insert.mp p with rfl|m
    · exact mem_sdiff.mpr ⟨w,lost (mem_singleton_self _)⟩
    refine mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,fun h => ?_⟩
    obtain ⟨e,em,ye⟩ := mem_biUnion.mp h
    obtain ⟨j,jm,rfl⟩ := pair_at c (outside em).1 ye
    exact disjoint_left.mp (outside em).2 jm
      (mem_singleton.mpr (leaf_unique m (adjacent.mpr (outside em).1)))

theorem star_gone (E : Fam α) (v : α) : E \ starless E v = incident E v := by
  ext e
  simp [starless,discard,incident]
  tauto

theorem star_toll (c : PairCover E T) (w : v ∈ supp E) (m : Finset α → ℕ) :
    toll E (starless E v) m = (leaves E v).card+1 + ∑ e ∈ incident E v, m e := by
  have u : v ∉ leaves E v := fun p => no_loop c v (mem_filter.mp p).1
  rw [toll,star_missing c w,card_insert_of_notMem u,star_gone]

end Screening.Split.High
