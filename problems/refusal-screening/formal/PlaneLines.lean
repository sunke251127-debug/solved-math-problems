import PlaneTerms

/-! Products of lines are monic in the first coordinate.
The leading term bounds the width of all pivot levels. -/
namespace Screening.Plane
open Finset
variable {α β : Type} {X Y : α → ℚ} {E : Finset α} {n i d : ℕ}

def line (X Y : α → ℚ) (q : ℚ) (z : α) : ℚ :=
  X z + q * Y z + q ^ 2

def factors (X Y : α → ℚ) (code : β → ℚ) (T : Finset β) (z : α) :=
  ∏ u ∈ T, line X Y (code u) z

theorem monic (X Y : α → ℚ) (code : β → ℚ) (T : Finset β) :
    ∃ g, Low X Y T.card T.card g ∧
      ∀ z, factors X Y code T z = term X Y T.card T.card z + g z := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty]
    exact ⟨_,.zero,by simp [term,factors]⟩
  | @insert u S un ih =>
    obtain ⟨g,l,eq⟩ := ih
    rw [card_insert_of_notMem un]
    let q := code u
    have v : Low X Y S.card (S.card+1) (factors X Y code S) := by
      have l' : Low X Y S.card (S.card+1) (term X Y S.card S.card) :=
        .one le_rfl (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)
      rw [show factors X Y code S = _ from funext eq]
      exact .add l' (l.widen (by omega))
    have w := v.mulY
    have r : Low X Y (S.card+1) (S.card+1) (factors X Y code S) :=
      v.widen (by omega)
    refine ⟨_, .add l.mulX (.add (w.scale q) (r.scale (q^2))), ?_⟩
    intro z
    have step : factors X Y code (insert u S) z =
        (X z + q * Y z + q ^ 2) * factors X Y code S z := by
      simp only [factors,prod_insert un,line,q]
    have xx : term X Y (S.card+1) (S.card+1) z = X z * term X Y S.card S.card z :=
      (congrFun (prodX X Y S.card S.card) z).symm
    rw [step,xx,eq]
    ring

theorem pool (X Y : α → ℚ) (code : β → ℚ) (T : Finset β) :
    Low X Y T.card (T.card+1) (factors X Y code T) := by
  obtain ⟨g,l,p⟩ := monic X Y code T
  rw [show factors X Y code T = _ from funext p]
  exact .add (.one le_rfl (by unfold Before;omega)) (l.widen (by omega))

theorem vanishes (code : β → ℚ) (T : Finset β)
    (h : ∀ z ∈ E, ∃ v ∈ T, line X Y (code v) z = 0) :
    Dep X Y E T.card T.card := by
  obtain ⟨g,l,p⟩ := monic X Y code T
  refine ⟨_,l.scale (-1),?_⟩
  intro z m
  obtain ⟨v,u,q⟩ := h z m
  have w : factors X Y code T z = 0 := Finset.prod_eq_zero u q
  rw [p] at w
  linarith

def Clipped (X Y : α → ℚ) (E : Finset α) (t : ℕ) :=
  ∀ d i : ℕ, i ≤ d → t ≤ i → Dep X Y E d i

theorem truncate (h : Dep X Y E n n) : Clipped X Y E n := by
  intro d i l q
  have v : ∀ j, n ≤ j → Dep X Y E j j := by
    intro j jn
    induction j, jn using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact ih.mulX
  induction d, l using Nat.le_induction with
  | base => exact v i q
  | succ d hd ih => exact ih.mulY hd

theorem Clipped.down {F : Finset α} (h : Clipped X Y F n) (s : E ⊆ F) :
    Clipped X Y E n := fun d i l q => (h d i l q).down s

end Screening.Plane
