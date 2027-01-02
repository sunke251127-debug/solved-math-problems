import SplitOpt
import SplitReduce

/-! Accounting on three exterior neighbourhoods. Directed savings
require an inclusion; when both other rows are omitted there can be a
single common forced point outside the current row. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}

def rebate (X Y : Finset α) :=
  if Y ⊆ X then X \ Y else ∅

def special (X Y Z : Finset α) :=
  if ¬Y ⊆ X ∧ ¬Z ⊆ X ∧ ((Y ∪ Z) \ X).card ≤ 1 then X \ (Y ∪ Z) else ∅

def gain (X Y : Finset α) : ℤ :=
  (rebate X Y).card + (rebate Y X).card

def correction (X Y Z : Finset α) : ℤ :=
  (special X Y Z).card + (special Y X Z).card + (special Z X Y).card

def row (s : ℕ) (X : Finset α) : ℤ :=
  (X.card:ℤ)*(s+2-(X.card:ℤ))

def amount (s : ℕ) (X Y : Finset α) (extra : ℤ) : ℤ :=
  (s:ℤ)+2-(X ∪ Y).card+extra

def full (s : ℕ) (X Y Z : Finset α) (B : ℤ) : ℤ :=
  3+row s X+row s Y+row s Z+(X ∪ Y ∪ Z).card+B

theorem gain_comm (X Y : Finset α) : gain X Y = gain Y X := by
  unfold gain
  omega

theorem gain_of_sub (h : Y ⊆ X) :
    gain X Y = (X.card:ℤ) - Y.card := by
  have c := card_sdiff_add_card_eq_card h
  have z : rebate Y X = ∅ := by
    unfold rebate
    split
    · exact sdiff_eq_empty_iff_subset.mpr h
    · rfl
  unfold gain
  rw [z,rebate,if_pos h,card_empty]
  omega

theorem no_gain (a : ¬Y ⊆ X) (b : ¬X ⊆ Y) : gain X Y = 0 := by
  simp [gain,rebate,a,b]

theorem gain_cases (X Y : Finset α) :
    gain X Y = 0 ∨ gain X Y = (X.card:ℤ)-Y.card ∨ gain X Y = (Y.card:ℤ)-X.card := by
  by_cases a : Y ⊆ X
  · exact Or.inr (Or.inl (gain_of_sub a))
  by_cases b : X ⊆ Y
  · rw [gain_comm,gain_of_sub b]; omega
  exact Or.inl (no_gain a b)

theorem rebate_sub (X Y : Finset α) : rebate X Y ⊆ X := by
  unfold rebate
  split
  · exact sdiff_subset
  · exact empty_subset _

theorem special_sub (X Y Z : Finset α) : special X Y Z ⊆ X \ (Y ∪ Z) := by
  unfold special
  split
  · exact Subset.rfl
  · exact empty_subset _

theorem special_swap (X Y Z : Finset α) : special X Y Z = special X Z Y := by
  unfold special
  rw [union_comm Z Y]
  by_cases h : Y ⊆ X <;> by_cases g : Z ⊆ X <;> simp [h,g]

theorem correction_swap (X Y Z : Finset α) : correction X Y Z = correction Y X Z := by
  unfold correction
  rw [special_swap Z X Y]
  omega

theorem correction_turn (X Y Z : Finset α) : correction X Y Z = correction Z X Y := by
  unfold correction
  rw [special_swap X Y Z, special_swap Y X Z]
  omega

theorem two_unions (X Y Z : Finset α) :
    (X ∪ Y ∪ Z).card + X.card ≤ (X ∪ Y).card + (X ∪ Z).card := by
  have e : (X ∪ Y) ∪ (X ∪ Z) = X ∪ Y ∪ Z := by
    rw [← union_assoc,union_comm (X ∪ Y) X,← union_assoc,union_idempotent]
  have g := card_union_add_card_inter (X ∪ Y) (X ∪ Z)
  rw [e] at g
  have q : X ⊆ (X ∪ Y) ∩ (X ∪ Z) :=
    fun _ m => mem_inter.mpr ⟨mem_union_left _ m,mem_union_left _ m⟩
  have h := card_le_card q
  omega

theorem union_rotate (X Y Z : Finset α) : X ∪ Y ∪ Z = Z ∪ X ∪ Y := by
  rw [union_comm (X ∪ Y),union_assoc]

theorem union_switch (X Y Z : Finset α) : X ∪ Y ∪ Z = Y ∪ X ∪ Z := by
  rw [union_comm X Y]

theorem triple_card (X Y Z : Finset α) :
    (X ∪ Y ∪ Z).card ≤ X.card+Y.card+Z.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- Each linear bound for the non-quadratic contribution can be
checked just by its three coefficients. -/
theorem envelope {B u v w a : ℤ}
    (bound : ((X ∪ Y ∪ Z).card:ℤ)+B ≤
        u*X.card+v*Y.card+w*Z.card+a)
    (econ : (2*((s:ℤ)+2))*(u+v+w)+u^2+v^2+w^2+4*a < 8*((s:ℤ)+2)) :
    full s X Y Z B < (target 3 s:ℤ) := by
  have ht : 3*((s:ℤ)+2)^2 + 8*((s:ℤ)+2) ≤ 4*((target 3 s:ℤ)-3) := by
    rw [three]
    have h : 3*s*s ≤ 4*((3*s*s+3)/4) := by omega
    have i : 3*(s:ℤ)*s ≤ 4*(((3*s*s+3)/4:ℕ):ℤ) := by exact_mod_cast h
    push_cast
    nlinarith
  unfold full row
  nlinarith [sq_nonneg (2*(X.card:ℤ)-(s+2)-u),sq_nonneg (2*(Y.card:ℤ)-(s+2)-v),
    sq_nonneg (2*(Z.card:ℤ)-(s+2)-w)]

end Screening.Split.Three
