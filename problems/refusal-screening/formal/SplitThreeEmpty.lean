import SplitThreeEdges

/-! The empty internal graph.  Cover all inclusion orders explicitly,
and account once for the possible exceptional private row. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}


def basic (s : ℕ) (X Y Z : Finset α) :=
  full s X Y Z (gain X Y + gain X Z + gain Y Z)

theorem basic_swap (s : ℕ) (X Y Z : Finset α) : basic s X Y Z = basic s Y X Z := by
  unfold basic full
  rw [union_switch X Y Z,gain_comm Y X]
  omega

theorem basic_turn (s : ℕ) (X Y Z : Finset α) : basic s X Y Z = basic s Z X Y := by
  unfold basic full
  rw [union_rotate X Y Z,gain_comm Z X,gain_comm Z Y]
  omega

theorem chain (hs : 1 ≤ s) (a : Y ⊆ X) (b : Z ⊆ Y) :
    basic s X Y Z < target 3 s := by
  have c := Subset.trans b a
  unfold basic
  apply envelope (u:=3) (v:=0) (w:=-2) (a:=0)
  · rw [union_eq_left.mpr a,union_eq_left.mpr c,gain_of_sub a,gain_of_sub b,gain_of_sub c]
    omega
  · linarith

theorem comparable (hs : 1 ≤ s) (a : Y ⊆ X) (Z : Finset α) :
    basic s X Y Z < target 3 s := by
  by_cases b : Z ⊆ Y
  · exact chain hs a b
  by_cases c : X ⊆ Z
  · rw [basic_turn]; exact chain hs c a
  by_cases d : Z ⊆ X
  · by_cases e : Y ⊆ Z
    · rw [basic_turn,basic_swap]; exact chain hs d e
    · unfold basic
      apply envelope (u:=3) (v:=-1) (w:=-1) (a:=0)
      · rw [union_eq_left.mpr a,union_eq_left.mpr d,gain_of_sub a,gain_of_sub d,no_gain b e]
        omega
      · linarith
  · by_cases e : Y ⊆ Z
    · have w := card_le_card (show Y ⊆ X ∩ Z from subset_inter a e)
      have g := card_union_add_card_inter X Z
      unfold basic
      apply envelope (u:=2) (v:=-3) (w:=2) (a:=0)
      · rw [union_eq_left.mpr a,gain_of_sub a,no_gain d c,gain_comm Y Z,gain_of_sub e]
        omega
      · linarith
    · have g := card_union_le X Z
      unfold basic
      apply envelope (u:=2) (v:=-1) (w:=1) (a:=0)
      · rw [union_eq_left.mpr a,gain_of_sub a,no_gain d c,no_gain b e]
        omega
      · linarith

theorem baseline (hs : 1 ≤ s) (X Y Z : Finset α) : basic s X Y Z < target 3 s := by
  by_cases a : Y ⊆ X
  · exact comparable hs a _
  by_cases b : X ⊆ Y
  · rw [basic_swap]; exact comparable hs b _
  by_cases c : X ⊆ Z
  · rw [basic_turn]; exact comparable hs c _
  by_cases d : Z ⊆ X
  · rw [basic_turn,basic_swap]; exact comparable hs d _
  by_cases e : Y ⊆ Z
  · rw [basic_swap,basic_turn]; exact comparable hs e _
  by_cases f : Z ⊆ Y
  · rw [basic_turn,basic_turn]; exact comparable hs f _
  have g := triple_card X Y Z
  unfold basic
  apply envelope (u:=1) (v:=1) (w:=1) (a:=0)
  · rw [no_gain a b,no_gain d c,no_gain f e]; omega
  · linarith

def emptyScore (s : ℕ) (X Y Z : Finset α) :=
  full s X Y Z (gain X Y + gain X Z + gain Y Z + correction X Y Z)

theorem empty_turn (s : ℕ) (X Y Z : Finset α) :
    emptyScore s X Y Z = emptyScore s Z X Y := by
  unfold emptyScore full
  rw [union_rotate X Y Z,gain_comm Z X,gain_comm Z Y,correction_turn X Y Z]
  omega

theorem single_outside (b : ¬Z ⊆ X) (cnt : ((Y ∪ Z) \ X).card ≤ 1) :
    Y ⊆ X ∪ Z := by
  have q : Z \ X ⊆ (Y ∪ Z) \ X := by
    intro i m
    simp only [mem_sdiff,mem_union] at *
    tauto
  have n : (Z \ X).card ≠ 0 := fun h => b (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h))
  have e := eq_of_subset_of_card_le q (by omega)
  intro i m
  by_cases f : i ∈ X
  · exact mem_union_left _ f
  have z : i ∈ (Y ∪ Z) \ X := mem_sdiff.mpr ⟨mem_union_left _ m,f⟩
  rw [← e] at z
  exact mem_union_right _ (mem_sdiff.mp z).1

theorem private_bound (X Y Z : Finset α) :
    (special X Y Z).card + Y.card ≤ (X ∪ Y ∪ Z).card := by
  have a : special X Y Z ⊆ (X ∪ Y ∪ Z) \ Y := by
    intro i m
    obtain ⟨p,q⟩ := mem_sdiff.mp (special_sub X Y Z m)
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ p),fun u => q (mem_union_left _ u)⟩
  have d := card_sdiff_add_card_eq_card (show Y ⊆ X ∪ Y ∪ Z from
    Subset.trans subset_union_right subset_union_left)
  have c := card_le_card a
  omega

theorem exceptional (hs : 1 ≤ s) (n : special X Y Z ≠ ∅) :
    emptyScore s X Y Z < target 3 s := by
  have h : ¬Y ⊆ X ∧ ¬Z ⊆ X ∧ ((Y ∪ Z) \ X).card ≤ 1 := by
    by_contra h
    exact n (if_neg h)
  obtain ⟨a,b,c⟩ := h
  have ys := single_outside b c
  have zs := single_outside a (Y:=Z) (by rw [union_comm]; exact c)
  have py : special Y X Z = ∅ := by
    have d := special_sub Y X Z
    rw [sdiff_eq_empty_iff_subset.mpr ys] at d
    exact Subset.antisymm d (empty_subset _)
  have pz : special Z X Y = ∅ := by
    have d := special_sub Z X Y
    rw [sdiff_eq_empty_iff_subset.mpr zs] at d
    exact Subset.antisymm d (empty_subset _)
  obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr n
  obtain ⟨ix,io⟩ := mem_sdiff.mp (special_sub X Y Z m)
  have nx : ¬X ⊆ Y := fun w => io (mem_union_left _ (w ix))
  have nz : ¬X ⊆ Z := fun w => io (mem_union_right _ (w ix))
  have y : 1 ≤ Y.card := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (fun h => a (h ▸ empty_subset _)))
  have z : 1 ≤ Z.card := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (fun h => b (h ▸ empty_subset _)))
  have u : (X ∪ Y ∪ Z).card ≤ X.card+1 := by
    have g : X ∪ Y ∪ Z ⊆ X ∪ ((Y ∪ Z) \ X) := by
      intro v vm
      simp only [mem_union,mem_sdiff] at *
      tauto
    have q := (card_le_card g).trans (card_union_le _ _)
    omega
  have cy := private_bound X Y Z
  have cz := private_bound X Z Y
  rw [special_swap X Z Y,union_assoc X Z Y,union_comm Z Y,← union_assoc] at cz
  have w := abs_gain Y Z
  unfold emptyScore
  apply envelope (u:=2) (v:=0) (w:=0) (a:=1)
  · rw [no_gain a nx,no_gain b nz,correction,py,pz,card_empty]
    omega
  · linarith

theorem no_edges (hs : 1 ≤ s) (X Y Z : Finset α) :
    emptyScore s X Y Z < target 3 s := by
  by_cases x : special X Y Z = ∅
  · by_cases y : special Y X Z = ∅
    · by_cases z : special Z X Y = ∅
      · simpa [emptyScore,correction,x,y,z,basic] using baseline hs X Y Z
      · rw [empty_turn]; exact exceptional hs z
    · rw [empty_turn,empty_turn]
      rw [special_swap] at y
      exact exceptional hs y
  · exact exceptional hs x

end Screening.Split.Three
