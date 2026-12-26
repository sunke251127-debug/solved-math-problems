import DeepCells

/-! Six or more external neighbours. Equality in this estimate forces
a single cell. Count the two exterior rows and the rows meeting the set. -/
namespace Hex.Honey
open Finset
variable {A : Finset Pt} {p q : Pt}

abbrev fringe (A : Finset Pt) := coat A ∅
def horizontal (A : Finset Pt) (v : ℤ) := A.filter (fun q => q.2=v)
theorem horiz_mem {v : ℤ} : p ∈ horizontal A v ↔ p ∈ A ∧ p.2=v := mem_filter

theorem on_fringe (h : p ∈ A) (i : I) (n : p+dir i ∉ A) : p+dir i ∈ fringe A :=
  in_coat.mpr ⟨⟨p,h,i,rfl⟩,n,notMem_empty _⟩

theorem row_sides (h : p ∈ A) : 2 ≤ (horizontal (fringe A) p.2).card := by
  have n : (horizontal A p.2).Nonempty := ⟨p,horiz_mem.mpr ⟨h,rfl⟩⟩
  obtain ⟨l,ml,low⟩ := exists_min_image _ Prod.fst n
  obtain ⟨r,mr,high⟩ := exists_max_image _ Prod.fst n
  have e := low _ mr
  obtain ⟨a,b⟩ := horiz_mem.mp ml
  obtain ⟨c,d⟩ := horiz_mem.mp mr
  have u : l+dir 3 ∈ horizontal (fringe A) p.2 := by
    refine horiz_mem.mpr ⟨on_fringe a 3 (fun z => ?_),show l.2+0=p.2 by omega⟩
    have : l.1 ≤ l.1+(-1) := low _ (horiz_mem.mpr ⟨z,show l.2+0=p.2 by omega⟩)
    omega
  have v : r+dir 0 ∈ horizontal (fringe A) p.2 := by
    refine horiz_mem.mpr ⟨on_fringe c 0 (fun z => ?_),show r.2+0=p.2 by omega⟩
    have : r.1+1 ≤ r.1 := high _ (horiz_mem.mpr ⟨z,show r.2+0=p.2 by omega⟩)
    omega
  have diff : l+dir 3 ≠ r+dir 0 := by
    intro z
    have : l.1+(-1)=r.1+1 := congrArg Prod.fst z
    omega
  exact one_lt_card.mpr ⟨_,u,_,v,diff⟩

theorem top_pair (h : p ∈ A) (b : ∀ q ∈ A, q.2 ≤ p.2) :
    ({p+dir 1,p+dir 2} : Finset Pt) ⊆ horizontal (fringe A) (p.2+1) := by
  have a (i : I) (e : (dir i).2=1) : p+dir i ∈ horizontal (fringe A) (p.2+1) := by
    have x : (p+dir i).2 = p.2+1 := by rw [Prod.snd_add,e]
    refine horiz_mem.mpr ⟨on_fringe h i (fun z => ?_),x⟩
    have := b _ z
    omega
  rw [insert_subset_iff,singleton_subset_iff]
  exact ⟨a 1 rfl,a 2 rfl⟩

theorem bottom_pair (h : p ∈ A) (b : ∀ q ∈ A, p.2 ≤ q.2) :
    2 ≤ (horizontal (fringe A) (p.2-1)).card := by
  have a (i : I) (e : (dir i).2= -1) : p+dir i ∈ horizontal (fringe A) (p.2-1) := by
    have x : (p+dir i).2 = p.2-1 := by rw [Prod.snd_add,e,sub_eq_add_neg]
    refine horiz_mem.mpr ⟨on_fringe h i (fun z => ?_),x⟩
    have := b _ z
    omega
  exact one_lt_card.mpr ⟨_,a 4 rfl,_,a 5 rfl,
    fun z => (show (4:I)≠5 by decide) (dir_inj (add_left_cancel z))⟩

theorem row_pair_le {u v : ℤ} (d : u ≠ v) :
    (horizontal A u).card+(horizontal A v).card ≤ A.card := by
  have r : Disjoint (horizontal A u) (horizontal A v) :=
    disjoint_left.mpr fun _ h k => d ((horiz_mem.mp h).2.symm.trans (horiz_mem.mp k).2)
  rw [← card_union_of_disjoint r]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

theorem fringe_min (n : A.Nonempty) :
    6 ≤ (fringe A).card ∧ ((fringe A).card=6 → A.card=1) := by
  obtain ⟨a,ma,lo⟩ := exists_min_image _ Prod.snd n
  obtain ⟨b,mb,hi⟩ := exists_max_image _ Prod.snd n
  have h := lo _ mb
  let mid := (fringe A).filter (fun u => a.2 ≤ u.2 ∧ u.2 ≤ b.2)
  have t (p : Pt) (m : p ∈ A) :
      horizontal mid p.2=horizontal (fringe A) p.2 := by
    ext q
    simp only [horiz_mem,mid,mem_filter]
    have l := lo _ m
    have r := hi _ m
    grind
  have midpair (p : Pt) (m : p ∈ A) : 2 ≤ (horizontal mid p.2).card := by
    rw [t p m]
    exact row_sides m
  have g := (midpair a ma).trans (card_le_card (show horizontal mid a.2 ⊆ mid from filter_subset ..))
  let l := horizontal (fringe A) (a.2-1)
  let u := horizontal (fringe A) (b.2+1)
  have dl : Disjoint mid l := by
    refine disjoint_left.mpr (fun _ x y => ?_)
    have := (mem_filter.mp x).2
    have := (horiz_mem.mp y).2
    omega
  have dr : Disjoint (mid ∪ l) u := by
    refine disjoint_left.mpr (fun _ x y => ?_)
    have := (horiz_mem.mp y).2
    rcases mem_union.mp x with z|z
    · have := (mem_filter.mp z).2
      omega
    · have := (horiz_mem.mp z).2
      omega
  have c := card_le_card (show (mid ∪ l) ∪ u ⊆ fringe A from
    union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..))
  rw [card_union_of_disjoint dr,card_union_of_disjoint dl] at c
  have bl : 2 ≤ l.card := bottom_pair ma lo
  have cp (p : Pt) : ({p+dir 1,p+dir 2} : Finset Pt).card=2 := by
    have e : p+dir 1 ≠ p+dir 2 :=
      fun z => (show (1:I) ≠ 2 by decide) (dir_inj (add_left_cancel z))
    simp [e]
  have bu : 2 ≤ u.card := (cp b).ge.trans (card_le_card (top_pair mb hi))
  refine ⟨by omega,fun z => ?_⟩
  have e : a.2=b.2 := by
    by_contra ne
    have := row_pair_le (A:=mid) ne
    have := midpair a ma
    have := midpair b mb
    omega
  have top (p : Pt) (m : p ∈ A) : ({p+dir 1,p+dir 2} : Finset Pt)=u := by
    have f : p.2=b.2 := by have := lo _ m;have := hi _ m;omega
    have r := top_pair m (by rw [f];exact hi)
    rw [f] at r
    exact eq_of_subset_of_card_le r (by rw [cp];omega)
  suffices A={b} by rw [this,card_singleton]
  refine Subset.antisymm (fun p m => ?_) (singleton_subset_iff.mpr mb)
  have k := (top p m).trans (top b mb).symm
  have x : p+dir 1 ∈ ({b+dir 1,b+dir 2} : Finset Pt) := k ▸ mem_insert_self ..
  have y : p+dir 2 ∈ ({b+dir 1,b+dir 2} : Finset Pt) := k ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at x y
  rw [mem_singleton]
  rcases x with x|x
  · exact add_right_cancel x
  rcases y with y|y
  · have l : p.1+0=b.1+(-1) := congrArg Prod.fst x
    have r : p.1+(-1)=b.1+0 := congrArg Prod.fst y
    omega
  exact add_right_cancel y

end Hex.Honey
