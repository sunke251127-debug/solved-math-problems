import ThirdCycle

/-! A finite set with a fixed-point-free involution has even cardinality. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

theorem paired_card {α : Type} {X : Finset α} {f : α → α}
    (p : Function.Involutive f) (s : ∀ i ∈ X, f i ∈ X)
    (n : ∀ i ∈ X, f i≠i) : 2 ∣ X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with e|⟨i,m⟩
    · simp [e]
    let Y : Finset α := {i,f i}
    have sub : Y ⊆ X := insert_subset m (singleton_subset_iff.mpr (s i m))
    have odd : i ≠ f i := (n i m).symm
    have sz : Y.card=2 := by simp [Y,odd]
    have clear : ∀ j ∈ X \ Y, f j ∈ X \ Y := by
      intro j h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      refine mem_sdiff.mpr ⟨s _ a,fun z => b ?_⟩
      simp only [Y,mem_insert,mem_singleton] at z ⊢
      rcases z with q|q
      · exact .inr ((p j).symm.trans (congrArg f q))
      exact .inl (p.injective q)
    have lt : X \ Y ⊂ X :=
      ⟨sdiff_subset,fun v => (mem_sdiff.mp (v m)).2 (by simp [Y])⟩
    have d := ih _ lt clear (fun j h => n j (mem_sdiff.mp h).1)
    rw [card_sdiff_of_subset sub,sz] at d
    have := card_le_card sub
    omega

end Hex.Honey
