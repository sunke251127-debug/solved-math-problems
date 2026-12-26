import Colour

namespace Hex.Rooted
open scoped Classical
variable {α β : Type}

theorem embed (T : Rooted α) (f : α → β) (h : Function.Injective f) :
    ∃ U : Rooted β, ∀ a, U.parent (f a)=f (T.parent a) := by
  let p := fun b => if m : ∃ x, f x=b then f (T.parent m.choose) else b
  let k := fun b => if m : ∃ x, f x=b then T.height m.choose else 0
  have a (x) : p (f x)=f (T.parent x) := by
    have m : ∃ y, f y=f x := ⟨_,rfl⟩
    rw [show p (f x)=f (T.parent m.choose) from dif_pos m,h m.choose_spec]
  have z (x) : k (f x)=T.height x := by
    have m : ∃ y, f y=f x := ⟨_,rfl⟩
    rw [show k (f x)=T.height m.choose from dif_pos m,h m.choose_spec]
  have d (b) (n : p b ≠ b) : k (p b) < k b := by
    by_cases m : ∃ x, f x=b
    · obtain ⟨x,rfl⟩ := m
      rw [a,z,z]
      apply T.descent
      exact fun t => n ((a x).trans (congrArg f t))
    exact (n (dif_neg m)).elim
  exact ⟨⟨p,k,d⟩,a⟩
end Hex.Rooted
