import SplitHighUniform

/-! Oriented claims on the uniform ordering. A leaf can run ahead of
all the other leaves at its centre. Only nontrivial ties are split. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


abbrev deg (E : Fam α) (a : α) := (nbr E a).card

def leaves (E : Fam α) (v : α) := (nbr E v).filter (fun a => deg E a = 1)

def omitSet (E : Fam α) (a v : α) :=
  if deg E a = 1 then leaves E v else {a}

def cutDown (E : Fam α) (C : Finset α → Finset α) (a v : α) :=
  patch C {a,v} \ omitSet E a v

def room (E : Fam α) (C : Finset α → Finset α) (a v j : α) :=
  patch C {a,v} ∪ nbr E j

def share (E : Fam α) (a v j : α) : ℚ :=
  if j ∈ nbr E a then 0
  else if j ∈ nbr E v then
    if deg E a = 1 ∧ deg E j = 1 then 0
    else (deg E j:ℚ) / (deg E a + (deg E j:ℚ))
  else 1

theorem flip : j ∈ nbr E v ↔ v ∈ nbr E j := by
  rw [adjacent,adjacent,pair_comm]

theorem pair_left (p : {a,v} ∈ E) : a ∈ nbr E v := flip.mpr (adjacent.mpr p)

theorem pos_left (p : {a,v} ∈ E) : 0 < deg E a :=
  card_pos.mpr ⟨v,adjacent.mpr p⟩

theorem no_loop (c : PairCover E T) (x : α) : x ∉ nbr E x :=
  fun p => distinct c (adjacent.mp p) rfl

theorem leaf_unique (p : j ∈ leaves E v) (n : x ∈ nbr E j) : x=v := by
  have e := flip.mp (mem_filter.mp p).1
  have h : nbr E j = {v} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr e)
      (by simpa using (mem_filter.mp p).2.le)).symm
  exact mem_singleton.mp (h ▸ n : x ∈ ({v} : Finset α))

theorem in_omit (p : {a,v} ∈ E) : a ∈ omitSet E a v := by
  unfold omitSet
  split
  · exact mem_filter.mpr ⟨pair_left p,by assumption⟩
  · simp

theorem omit_sub (p : {a,v} ∈ E) : omitSet E a v ⊆ nbr E v := by
  unfold omitSet
  split
  · exact filter_subset _ _
  · exact singleton_subset_iff.mpr (pair_left p)

theorem omit_leaf (m : j ∈ omitSet E a v) (ne : j ≠ a) :
    deg E a=1 ∧ j ∈ leaves E v := by
  unfold omitSet at m
  split at m
  · exact ⟨by assumption,m⟩
  · exact (ne (mem_singleton.mp m)).elim

theorem share_le (E : Fam α) (a v j : α) : share E a v j ≤ 1 := by
  unfold share
  split
  · norm_num
  split
  · rename_i h
    have z : 0 < (deg E j:ℚ) := by exact_mod_cast pos_left (adjacent.mp (flip.mp h))
    split
    · norm_num
    · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  · exact le_rfl

abbrev Tag (α : Type) := (α × α) × Option α

def ways (e : Finset α) := (e ×ˢ e).filter (fun q => q.1 ≠ q.2)
def reserve (C : Finset α → Finset α) (e : Finset α) := insert none ((C e).image some)
def cards (C : Finset α → Finset α) (e : Finset α) := ways e ×ˢ reserve C e
def deck (E : Fam α) (C : Finset α → Finset α) := E.biUnion (cards C)

theorem ways_pair (h : a ≠ v) :
    ways ({a,v} : Finset α) = {(a,v),(v,a)} := by
  ext ⟨i,k⟩
  simp only [ways,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
  grind

theorem mem_ways (p : e.card=2) : (a,v) ∈ ways e ↔ e={a,v} := by
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp p
  constructor
  · rw [ways_pair n]
    intro m
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact pair_comm _ _
  · intro q
    rw [q] at p ⊢
    have ne : a ≠ v := by rintro rfl; simp at p
    simp [ways_pair ne]

theorem mem_deck {k : Option α} (c : PairCover E T) :
    ((a,v),k) ∈ deck E C ↔ {a,v} ∈ E ∧ k ∈ reserve C {a,v} := by
  constructor
  · intro h
    obtain ⟨e,m,p⟩ := mem_biUnion.mp h
    obtain ⟨r,r'⟩ := mem_product.mp p
    obtain rfl := (mem_ways (c _ m).1).mp r
    exact ⟨m,r'⟩
  · rintro ⟨p,q⟩
    exact mem_biUnion.mpr ⟨_,p,mem_product.mpr ⟨(mem_ways (c _ p).1).mpr rfl,q⟩⟩

theorem separated (c : PairCover E T) (C : Finset α → Finset α) :
    (E : Set (Finset α)).PairwiseDisjoint (cards C) := by
  intro e em f fm ne
  apply disjoint_left.mpr
  rintro ⟨⟨a,v⟩,k⟩ p q
  exact ne (((mem_ways (c _ em).1).mp (mem_product.mp p).1).trans
    ((mem_ways (c _ fm).1).mp (mem_product.mp q).1).symm)

noncomputable def token (E : Fam α) (C : Finset α → Finset α) :
    Tag α → Reading α
  | ((a,v),none) => double a v (patch C {a,v}) (cutDown E C a v)
  | ((a,v),some j) => fun o => share E a v j * triple a j v (room E C a v j) o

end Screening.Split.High
