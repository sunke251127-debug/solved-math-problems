import SplitFunding

/-! Equality on a filled support. The integer optimizer forces both
the exterior size and each individual weight. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}
variable {m : Finset α → ℕ}

def Filled (E : Fam α) (T : Finset α) :=
  ∀ a ∈ supp E, (absent E T a).card=0

def Optimum (E : Fam α) (T : Finset α) (m : Finset α → ℕ) (s : ℕ) :=
  T ⊆ supp E ∧ E = eligible (supp E) T ∧
  (supp E \ T).card = best T.card s ∧ ∀ e ∈ E, m e = s+2-best T.card s

theorem filled_adj (f : Filled E T) (xt : x ∈ T) (ys : y ∈ supp E) (xy : x ≠ y) :
    {x,y} ∈ E := by
  have q := card_eq_zero.mp (f y ys)
  have v := sdiff_eq_empty_iff_subset.mp q
  have h := v (mem_erase.mpr ⟨xy,xt⟩)
  rw [pair_comm]
  exact adjacent.mp h

theorem filled_eq (c : PairCover E T) (f : Filled E T) :
    E = eligible (supp E) T := by
  ext e
  rw [mem_eligible]
  constructor
  · intro p
    obtain ⟨a,x,u,v⟩ := c e p
    exact ⟨fun y m => mem_biUnion.mpr ⟨e,p,m⟩,a,x,v,u⟩
  · rintro ⟨sub,two,x,m,u⟩
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact filled_adj f u (sub (by simp)) ne
    · rw [pair_comm]
      exact filled_adj f u (sub (by simp)) ne.symm

theorem universal (f : Filled E T) (xt : x ∈ T) :
    (supp E).card ≤ (nbr E x).card+1 := by
  have sub : supp E ⊆ insert x (nbr E x) := by
    intro y m
    by_cases n : y=x
    · exact mem_insert.mpr (Or.inl n)
    · exact mem_insert_of_mem (adjacent.mpr (filled_adj f xt m (Ne.symm n)))
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem choose_tests (h : Covered E T m t) :
    ∃ C : Finset α → Finset α, Tests E C ∧ ∀ e ∈ E, (C e).card+m e ≤ t := by
  choose! C p a z using h.tests
  exact ⟨C,⟨a,z⟩,p⟩

theorem count_filled (c : PairCover E T) (f : Filled E T) (sub : T ⊆ supp E)
    (ht : 3 ≤ T.card) (lo : 1 ≤ b) (h : (supp E).card = T.card+b) :
    E.card = T.card*b+T.card.choose 2 := by
  have a := card_eligible (b:=T.card+b-2) sub (by omega) (by omega) (by omega)
  have e := congrArg card (filled_eq c f)
  have z := capacity_formula (t:=T.card) (b:=T.card+b-2) (by omega) (by omega)
  rw [e,a]
  nlinarith [twicePairs T.card,congrArg (fun j : ℕ => T.card*j)
    (show T.card+b-2+2=T.card+b by omega)]

theorem filled_exact (h : Covered E T m (T.card+s)) (sub : T ⊆ supp E)
    (ht : 3 ≤ T.card) (hs : 1 ≤ s) (f : Filled E T)
    (lo : 1 ≤ (supp E \ T).card) (equality : target T.card s ≤ Score E T m) :
    Optimum E T m s := by
  obtain ⟨C,w,bud⟩ := choose_tests h
  let b := (supp E \ T).card
  have z : (supp E).card = T.card+b := by
    rw [Nat.add_comm]
    exact (card_sdiff_add_card_eq_card sub).symm
  have each (e : Finset α) (p : e ∈ E) : m e+b ≤ s+2 := by
    obtain ⟨x,xt,xe⟩ := (h.shape _ p).2
    have u := universal f xt
    have a := degree_le h.shape w p xe
    have cost := bud _ p
    omega
  have n := count_filled h.shape f sub ht lo z
  obtain ⟨x,xm⟩ := card_pos.mp lo
  obtain ⟨e,em,_⟩ := mem_biUnion.mp (mem_sdiff.mp xm).1
  have hi : b ≤ s+1 := by
    have a := each _ em
    have r := h.positive e em
    omega
  have p : (∑ _e ∈ E, (s+2-b)) = (s+2-b)*(T.card*b+T.card.choose 2) := by
    rw [sum_const,smul_eq_mul,n,mul_comm]
  have eq : (∑ e ∈ E, m e) ≤ ∑ _e ∈ E, (s+2-b) :=
    sum_le_sum fun e a => Nat.le_sub_of_add_le (each e a)
  have bound : Score E T m ≤ value T.card s b := by
    rw [p] at eq
    exact Nat.add_le_add_left eq _
  have u := value_le ht hs lo hi
  have opt : b = best T.card s := by
    by_contra ne
    exact (unique_best ht hs lo hi ne).not_ge (equality.trans bound)
  refine ⟨sub,filled_eq h.shape f,opt,?_⟩
  rw [← opt]
  intro g gm
  have up := Nat.le_sub_of_add_le (each _ gm)
  by_contra ne
  have a : (∑ e ∈ E, m e) < ∑ _e ∈ E, (s+2-b) :=
    sum_lt_sum (fun e q => Nat.le_sub_of_add_le (each e q)) ⟨g,gm,lt_of_le_of_ne up ne⟩
  rw [p] at a
  have t : Score E T m < value T.card s b := Nat.add_lt_add_left a _
  exact t.not_ge (u.trans equality)

end Screening.Split.Ordering
