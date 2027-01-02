import SplitThreeCore

/-! Upper bounds when at least one cover edge is present. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}


theorem abs_gain (X Y : Finset α) :
    gain X Y ≤ (X.card:ℤ)-Y.card ∨ gain X Y ≤ (Y.card:ℤ)-X.card := by
  have g := gain_cases X Y
  omega

theorem path (hs : 1 ≤ s) (X Y Z : Finset α) :
    full s X Y Z (amount s X Y 0 + amount s X Z 0 + gain Y Z) < target 3 s := by
  have h := two_unions X Y Z
  rcases abs_gain Y Z with h'|h'
  · apply envelope (u:=-1) (v:=1) (w:=-1) (a:=2*((s:ℤ)+2))
    · unfold amount; omega
    · linarith
  · apply envelope (u:=-1) (v:=-1) (w:=1) (a:=2*((s:ℤ)+2))
    · unfold amount; omega
    · linarith

/-- A cover point opposite an edge may omit at most one endpoint.
Combine the two possible savings by union on that row. -/
def onePay (X Y Z : Finset α) : ℤ :=
  (rebate X Z).card + (rebate Y Z).card + (rebate Z X ∪ rebate Z Y).card

def internalAdd (X Y Z : Finset α) : ℤ :=
  if Z ⊆ X ∪ Y then 1 else 0

theorem both_rebates (a : X ⊆ Z) (b : Y ⊆ Z) :
    (X ∪ Y ∪ Z).card + (rebate Z X ∪ rebate Z Y).card + X.card + Y.card =
    (X ∪ Y).card + 2*Z.card := by
  have u : rebate Z X ∪ rebate Z Y = Z \ (X ∩ Y) := by
    rw [rebate,rebate,if_pos a,if_pos b]
    ext e
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have q := card_union_add_card_inter X Y
  have h := card_sdiff_add_card_eq_card (show X ∩ Y ⊆ Z from
    Subset.trans inter_subset_left a)
  rw [u,union_eq_right.mpr (union_subset a b)]
  omega

theorem one (hs : 1 ≤ s) (X Y Z : Finset α) :
    full s X Y Z (amount s X Y (internalAdd X Y Z) + onePay X Y Z) < target 3 s := by
  by_cases h : Z ⊆ X ∪ Y
  · have val : onePay X Y Z ≤ gain X Z + gain Y Z := by
      have q := card_union_le (rebate Z X) (rebate Z Y)
      unfold onePay gain
      omega
    have base : (↑(X ∪ Y ∪ Z).card:ℤ) + (amount s X Y (internalAdd X Y Z) + onePay X Y Z)
        ≤ (s:ℤ)+3+gain X Z+gain Y Z := by
      rw [union_eq_left.mpr h,internalAdd,if_pos h,amount]
      omega
    rcases abs_gain X Z with hx|hx <;> rcases abs_gain Y Z with hy|hy
    · apply envelope (u:=1) (v:=1) (w:=-2) (a:=(s:ℤ)+3) <;> omega
    · apply envelope (u:=1) (v:=-1) (w:=0) (a:=(s:ℤ)+3) <;> omega
    · apply envelope (u:=-1) (v:=1) (w:=0) (a:=(s:ℤ)+3) <;> omega
    · apply envelope (u:=-1) (v:=-1) (w:=2) (a:=(s:ℤ)+3) <;> omega
  have nx : ¬Z ⊆ X := fun u => h (Subset.trans u subset_union_left)
  have ny : ¬Z ⊆ Y := fun u => h (Subset.trans u subset_union_right)
  rw [internalAdd,if_neg h,onePay,rebate,if_neg nx,rebate,if_neg ny,card_empty]
  by_cases a : X ⊆ Z
  · by_cases b : Y ⊆ Z
    · have q := both_rebates a b
      apply envelope (u:=-1) (v:=-1) (w:=2) (a:=(s:ℤ)+2)
      · unfold amount; omega
      · linarith
    · have g := card_sdiff_add_card_eq_card a
      have v := card_union_add_card_inter (X ∪ Y) Z
      have q := card_le_card (show X ⊆ (X ∪ Y) ∩ Z from subset_inter subset_union_left a)
      rw [rebate,if_pos a,rebate,if_neg b,union_empty]
      apply envelope (u:=-2) (v:=0) (w:=2) (a:=(s:ℤ)+2)
      · unfold amount; omega
      · linarith
  · by_cases b : Y ⊆ Z
    · have g := card_sdiff_add_card_eq_card b
      have v := card_union_add_card_inter (X ∪ Y) Z
      have q := card_le_card (show Y ⊆ (X ∪ Y) ∩ Z from subset_inter subset_union_right b)
      rw [rebate,if_neg a,rebate,if_pos b,empty_union]
      apply envelope (u:=0) (v:=-2) (w:=2) (a:=(s:ℤ)+2)
      · unfold amount; omega
      · linarith
    · have v := card_union_le (X ∪ Y) Z
      rw [rebate,if_neg a,rebate,if_neg b,empty_union,card_empty]
      apply envelope (u:=0) (v:=0) (w:=1) (a:=(s:ℤ)+2)
      · unfold amount; omega
      · linarith

omit [LinearOrder α] in
theorem single (s : ℕ) (X : Finset α) :
    3+3*row s X+3*((s:ℤ)+2)-2*X.card ≤ (target 3 s:ℤ) := by
  have ht : 3*((s:ℤ)+2)^2 + 8*((s:ℤ)+2) ≤ 4*((target 3 s:ℤ)-3) := by
    rw [three]
    have h : 3*s*s ≤ 4*((3*s*s+3)/4) := by omega
    have i : 3*(s:ℤ)*s ≤ 4*(((3*s*s+3)/4:ℕ):ℤ) := by exact_mod_cast h
    push_cast
    nlinarith
  have q (d : ℤ) : -1 ≤ 3*d^2+4*d := by
    by_cases h : d ≤ -1
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show 3*d+1 ≤ 0 by omega)
        (show d+1 ≤ 0 by omega)]
    · nlinarith [sq_nonneg d]
  have g := q (2*(X.card:ℤ)-(s+2))
  have u : 4*(3+3*row s X+3*((s:ℤ)+2)-2*X.card) ≤ 4*(target 3 s:ℤ)+1 := by
    unfold row
    nlinarith
  omega

theorem triangle (s : ℕ) (X Y Z : Finset α) :
    full s X Y Z (amount s X Y 0 + amount s X Z 0 + amount s Y Z 0) ≤ target 3 s := by
  have a := two_unions X Y Z
  have b := two_unions Y X Z
  have c := two_unions Z X Y
  rw [union_comm Y X] at b
  rw [← union_rotate,union_comm Z X,union_comm Z Y] at c
  have u : X.card + Y.card + Z.card ≤ 3*(X ∪ Y ∪ Z).card := by
    have f := card_le_card (show X ⊆ X ∪ Y ∪ Z from Subset.trans subset_union_left subset_union_left)
    have g := card_le_card (show Y ⊆ X ∪ Y ∪ Z from Subset.trans subset_union_right subset_union_left)
    have h := card_le_card (show Z ⊆ X ∪ Y ∪ Z from subset_union_right)
    omega
  have d := single s X
  have e := single s Y
  have f := single s Z
  unfold full amount
  omega

end Screening.Split.Three
