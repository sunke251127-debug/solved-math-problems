import TailCheck

/-! Assemble a row from consecutive sublists, keeping each kernel test small. -/
namespace Hex.Honey.Grow

theorem review_app {α β : Type} {check : α → β → Bool}
    {S U : List α} {T V : List β} (h : review check S T = true)
    (k : review check U V = true) : review check (S ++ U) (T ++ V) = true := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil => exact k
    | cons _ _ => simp [review] at h
  | cons a s ih =>
    cases T with
    | nil => simp [review] at h
    | cons b t =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨x, ih y⟩

theorem review_six {α β : Type} (check : α → β → Bool)
    (S S₀ S₁ S₂ S₃ S₄ S₅ : List α) (T₀ T₁ T₂ T₃ T₄ T₅ : List β)
    (e : S = S₀ ++ S₁ ++ S₂ ++ S₃ ++ S₄ ++ S₅)
    (h₀ : review check S₀ T₀=true) (h₁ : review check S₁ T₁=true)
    (h₂ : review check S₂ T₂=true) (h₃ : review check S₃ T₃=true)
    (h₄ : review check S₄ T₄=true) (h₅ : review check S₅ T₅=true) :
    review check S (T₀ ++ T₁ ++ T₂ ++ T₃ ++ T₄ ++ T₅)=true := by
  subst S
  exact review_app (review_app (review_app (review_app (review_app h₀ h₁) h₂) h₃) h₄) h₅

end Hex.Honey.Grow
