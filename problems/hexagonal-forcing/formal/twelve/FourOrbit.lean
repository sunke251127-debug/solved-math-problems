import PairParity

/-! Off the common fixed points a free action of two commuting involutions contributes four at a time. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

theorem orbit_card_four {α : Type} {X : Finset α} {f g : α → α}
    (u : Function.Involutive f) (v : Function.Involutive g) (c : Function.Commute f g)
    (s : ∀ i ∈ X, f i ∈ X) (t : ∀ i ∈ X, g i ∈ X)
    (p : ∀ i ∈ X, f i≠i) (q : ∀ i ∈ X, g i≠i) (r : ∀ i ∈ X, f i≠g i) :
    4 ∣ X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with e|⟨i,m⟩
    · simp [e]
    let Y : Finset α := {i,f i,g i,f (g i)}
    have h : f (g i)≠i := fun e => r _ m ((congrArg f e).symm.trans (u _))
    have l : f (g i)≠f i := fun e => q _ m (u.injective e)
    have sub : Y ⊆ X := by
      exact insert_subset m (insert_subset (s i m) (insert_subset (t i m)
        (singleton_subset_iff.mpr (s _ (t i m)))))
    have sz : Y.card=4 := by
      simp [Y,(p _ m).symm,(q _ m).symm,h.symm,r _ m,l.symm,(p _ (t _ m)).symm]
    have cf : ∀ j ∈ Y, f j ∈ Y := by
      simp only [Y,mem_insert,mem_singleton]
      intro j e
      rcases e with e|e|e|e <;> subst j
      · exact .inr (.inl rfl)
      · exact .inl (u _)
      · exact .inr (.inr (.inr rfl))
      exact .inr (.inr (.inl (u _)))
    have cg : ∀ j ∈ Y, g j ∈ Y := by
      simp only [Y,mem_insert,mem_singleton]
      intro j e
      rcases e with e|e|e|e <;> subst j
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (c _).symm))
      · exact .inl (v _)
      exact .inr (.inl ((c _).symm.trans (congrArg f (v _))))
    have lift {a : α → α} (y : Function.Involutive a) (w : ∀ j ∈ X, a j ∈ X)
        (b : ∀ j ∈ Y, a j ∈ Y) : ∀ j ∈ X \ Y, a j ∈ X \ Y := by
      intro j e
      obtain ⟨d,n⟩ := mem_sdiff.mp e
      exact mem_sdiff.mpr ⟨w j d,fun e => n ((y j) ▸ b _ e)⟩
    have lt : X \ Y ⊂ X :=
      ⟨sdiff_subset,fun b => (mem_sdiff.mp (b m)).2 (by simp [Y])⟩
    have d := ih _ lt (lift u s cf) (lift v t cg)
      (fun j e => p _ (mem_sdiff.mp e).1) (fun j e => q _ (mem_sdiff.mp e).1)
      (fun j e => r _ (mem_sdiff.mp e).1)
    rw [card_sdiff_of_subset sub,sz] at d
    have := card_le_card sub
    omega

end Hex.Honey
