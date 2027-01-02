import SplitHighStructure

/-! The extra unit at a leaf. Equality in the deletion estimate would
leave a clique and force all other incident edges to have full weight. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


theorem star_witness (q : Candidate E T m t c) (f : Full (starless E v) m (t-1) c)
    (n : {a,v} ∈ E) : ((leaves E v).erase a).card + m {a,v} ≤ c := by
  obtain ⟨W,cost,d,w⟩ := q.graph.tests _ n
  have top : v ∈ supp E := in_supp n (by simp)
  have cov : Meets (starless E v) W := by
    intro e em
    have z : e≠{a,v} := by
      intro eq
      exact disjoint_left.mp (outside em).2 (by rw [eq];simp : v ∈ e) (by simp)
    exact w _ (mem_erase.mpr ⟨z,(outside em).1⟩)
  have sub : (leaves E v).erase a ⊆ W \ supp (starless E v) := by
    intro x xm
    obtain ⟨z,r⟩ := mem_erase.mp xm
    have n1 := (mem_filter.mp r).1
    have g : ({x,v} : Finset α) ≠ {a,v} := by
      intro e
      have u : x ∈ ({a,v} : Finset α) := by rw [← e];simp
      exact (distinct q.graph.shape (adjacent.mp n1)).symm
        (mem_singleton.mp ((mem_insert.mp u).resolve_left z))
    obtain ⟨y,p,s⟩ := w _ (mem_erase.mpr ⟨g,adjacent.mp (flip.mp n1)⟩)
    have eq : y=x := (mem_insert.mp p).resolve_right (fun h =>
      disjoint_left.mp d (by simp [mem_singleton.mp h]) s)
    have miss : x ∈ supp E \ supp (starless E v) := by
      rw [star_missing q.graph.shape top]
      exact mem_insert_of_mem r
    exact mem_sdiff.mpr ⟨eq ▸ s,(mem_sdiff.mp miss).2⟩
  have h := full_cover f cov
  have b := card_le_card sub
  have y := card_sdiff_add_card_inter W (supp (starless E v))
  have := q.ht
  omega

theorem leaf_restriction (q : Candidate E T m t c) (n : {a,v} ∈ E) (ad : deg E a=1) :
    2 ≤ deg E v ∧ 1 ≤ (leaves E v).card ∧ (leaves E v).card ≤ deg E v ∧
    c*t+c+1 ≤ c*deg E v + (leaves E v).card + m {a,v} := by
  have p := leaf_owner n ad
  have vbig := large_endpoint q p
  have u : a ∈ leaves E v := mem_filter.mpr ⟨pair_left n,ad⟩
  have ht := q.ht
  have hc := q.hc
  have high := q.high
  refine ⟨by omega,card_pos.mpr ⟨a,u⟩,card_le_card (filter_subset _ _),?_⟩
  by_contra! bad
  obtain ⟨le,eq⟩ := owner q p n
  obtain ⟨f,w⟩ := eq (by omega)
  have lim := star_witness q f n
  have low := q.graph.positive _ n
  have card := card_erase_add_one u
  have all : nbr E v ⊆ leaves E v := by
    intro x xm
    by_contra r
    have m1 := adjacent.mp (flip.mp xm)
    have g : ({x,v} : Finset α) ≠ {a,v} := by
      intro e
      have b : x ∈ ({a,v} : Finset α) := by rw [← e];simp
      rcases mem_insert.mp b with eq'|b
      · exact r (eq'.symm ▸ u)
      exact distinct q.graph.shape m1 (mem_singleton.mp b)
    have wx := w _ (mem_erase.mpr ⟨g,mem_filter.mpr ⟨m1,by simp⟩⟩)
    have j := star_witness q f m1
    rw [wx,erase_eq_of_notMem r] at j
    omega
  have small := card_le_card all
  change deg E v ≤ (leaves E v).card at small
  have gap : deg E v + 1 ≤ t := by omega
  have z := Nat.mul_le_mul_left c gap
  rw [Nat.mul_add,Nat.mul_one] at z
  omega

end Screening.Split.High
