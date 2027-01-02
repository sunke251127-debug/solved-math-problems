import SplitThree
import SplitFilled

/-! Rigidity of the three labelled rows in equality. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}

variable {E : Fam α} {T C e : Finset α} {i j k y : α} {m : Finset α → ℕ}

open Screening.Split.Ordering

theorem equal_rows (hs : 1 ≤ s)
    (u : (target 3 s:ℤ) ≤ full s X Y Z (amount s X Y 0+amount s X Z 0+amount s Y Z 0)) :
    X=Y ∧ X=Z ∧ 0 < X.card := by
  have a := two_unions X Y Z
  have b := two_unions Y X Z
  have c := two_unions Z X Y
  rw [union_comm Y X] at b
  rw [← union_rotate,union_comm Z X,union_comm Z Y] at c
  have x : X ⊆ X ∪ Y ∪ Z := Subset.trans subset_union_left subset_union_left
  have y : Y ⊆ X ∪ Y ∪ Z := Subset.trans subset_union_right subset_union_left
  have z : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have h := card_le_card x
  have i := card_le_card y
  have j := card_le_card z
  have d := single s X
  have e := single s Y
  have f := single s Z
  unfold full amount at u
  have p := eq_of_subset_of_card_le x (by omega)
  have q := eq_of_subset_of_card_le y (by omega)
  have r := eq_of_subset_of_card_le z (by omega)
  have l : (target 3 s:ℤ) ≤ 3+3*row s X+3*((s:ℤ)+2)-2*X.card := by omega
  refine ⟨p.trans q.symm,p.trans r.symm,?_⟩
  by_contra! g
  rw [three,row,show X.card=0 by omega] at l
  simp only [Nat.cast_zero,zero_mul] at l
  omega

theorem full_rows (hs : 1 ≤ s) (h : Covered E T m (3+s)) (l : Labels T i j k)
    (p : {i,j} ∈ E) (q : {i,k} ∈ E) (r : {j,k} ∈ E)
    (eq : target 3 s ≤ Score E T m) :
    outsideStar E T i = outsideStar E T j ∧ outsideStar E T i = outsideStar E T k ∧
    0 < (outsideStar E T i).card := by
  have g := decompose h l
  rw [if_pos p,if_pos q,if_pos r] at g
  have a := no_rebate h l p q
  have b := no_rebate h l.swap (by rwa [pair_comm]) r
  have c := no_rebate h l.turn (by rwa [pair_comm]) (by rwa [pair_comm])
  have d := (inside h l p).2 (Or.inl q)
  have e' := (inside h l.turn.swap q).2 (Or.inl p)
  have j' := (inside h l.turn.turn r).2 (Or.inl (by rwa [pair_comm]))
  apply equal_rows hs
  unfold full
  omega

theorem triangle_tight (hs : 1 ≤ s) (h : Covered E T m (3+s)) (l : Labels T i j k)
    (eq : target 3 s ≤ Score E T m) : Optimum E T m s := by
  obtain ⟨p,q,r⟩ := (dichotomy hs h l).resolve_left (not_lt.mpr eq)
  obtain ⟨x,y,z⟩ := full_rows hs h l p q r eq
  have sub : supp E \ T ⊆ outsideStar E T i := by
    have u := starCover h.shape (Subset.refl T)
    have v : T.biUnion (outsideStar E T) = outsideStar E T i := by
      rw [l.all] at x y
      rw [l.all,biUnion_insert,biUnion_insert,singleton_biUnion,← x,← y,
        union_idempotent,union_idempotent]
    exact v ▸ u
  have someout : 1 ≤ (supp E \ T).card :=
    z.trans_le (card_le_card (filter_subset _ _))
  have allT : T ⊆ supp E := by
    intro a u
    rw [l.all] at u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact mem_biUnion.mpr ⟨_,p,by simp⟩
    · exact mem_biUnion.mpr ⟨_,p,by simp⟩
    · exact mem_biUnion.mpr ⟨_,q,by simp⟩
  have fill : Filled E T := by
    intro a am
    apply card_eq_zero.mpr
    apply sdiff_eq_empty_iff_subset.mpr
    intro v vm
    obtain ⟨va,vt⟩ := mem_erase.mp vm
    apply adjacent.mpr
    rw [l.all] at vt
    simp only [mem_insert,mem_singleton] at vt
    by_cases at' : a ∈ T
    · rw [l.all] at at'
      simp only [mem_insert,mem_singleton] at at'
      rcases at' with rfl|rfl|rfl <;> rcases vt with rfl|rfl|rfl <;>
        first | contradiction | assumption | rw [pair_comm];assumption
    · have w := sub (mem_sdiff.mpr ⟨am,at'⟩)
      rw [pair_comm]
      rcases vt with rfl|rfl|rfl
      · exact (mem_filter.mp w).2
      · rw [x] at w
        exact (mem_filter.mp w).2
      · rw [y] at w
        exact (mem_filter.mp w).2
  rw [← l.size] at h eq
  exact filled_exact h allT l.size.ge hs fill someout eq

theorem prescribed (hs : 1 ≤ s) (ht : T.card=3) (h : Covered E T m (T.card+s)) :
    Score E T m ≤ target T.card s ∧
    (Score E T m = target T.card s → Optimum E T m s) := by
  rw [ht] at h ⊢
  refine ⟨graph hs ht h,?_⟩
  obtain ⟨i,j,k,ij,ik,jk,u⟩ := card_eq_three.mp ht
  exact fun a => triangle_tight hs h ⟨ij,ik,jk,u⟩ a.ge

end Screening.Split.Three
