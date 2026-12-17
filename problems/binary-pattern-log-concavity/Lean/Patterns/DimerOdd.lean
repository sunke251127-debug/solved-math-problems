import Patterns.DimerExpose

/-! If the extra unpaired slot is chosen, only a three-slot
block remains. Otherwise it can be left outside a four-slot block. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {p : ℕ} {z a : ℝ} {s : List ℝ} {X Y : Coeffs}

theorem odd_left (hs : Bounded z (a::s)) :
    Related p 3 Grid.threeEdge (altered p ⊛ batch p z (a::s))
      (altered p ⊛ batch p z (a::s)) := by
  have ht := lift_left p hs.head
  exact ⟨_,_,_,ht,ht,hs.tail.all,(Length.assoc _ _ _).symm,(Length.assoc _ _ _).symm⟩

theorem odd_cross (hs : Bounded z s) (hy : Pick p z s Y) :
    Related p 3 Grid.threeEdge (altered p ⊛ batch p z s) (step p ⊛ Y) := by
  obtain ⟨b,Z,hb,hz,he,rfl⟩ := hy.expose hs
  rw [he]
  exact ⟨_,_,Z,lift_left p hb,lift_right p hb,hz,
    (Length.assoc _ _ _).symm,(Length.assoc _ _ _).symm⟩

theorem PickOdd.pairwise (hx : PickOdd p z s X) (hy : PickOdd p z s Y)
    (hs : Bounded z s) (hl : 1 ≤ s.length) :
    Related p 3 Grid.threeEdge X Y ∨
    ∃ U V, Related p 4 Grid.fourEdge U V ∧ X=step p ⊛ U ∧ Y=step p ⊛ V := by
  obtain _|⟨a,s⟩ := s
  · simp at hl
  cases hx with
  | first =>
    left
    cases hy with
    | first => exact odd_left hs
    | next hy => exact odd_cross hs hy
  | next hx =>
    cases hy with
    | first => exact Or.inl (odd_cross hs hx).symm
    | next hy =>
      cases s with
      | nil =>
        left
        have hh (T : Coeffs) (h : Pick p z [a] T) :
            T=raised p (a*z) ⊛ batch p z [] := by
          cases h with
          | here => rfl
          | later _ h => cases h
        rw [hh _ hx,hh _ hy]
        have ht := lift_right p hs.head
        exact ⟨_,_,_,ht,ht,hs.tail.all,(Length.assoc _ _ _).symm,(Length.assoc _ _ _).symm⟩
      | cons b s => exact Or.inr ⟨_,_,hx.pairwise hy hs (by simp),rfl,rfl⟩

end Patterns.Weighted.Dimer
