import RouteSharp
import Mathlib.Data.Fintype.Prod

/-! Realize networks by assigning a unique predecessor and a set
of possible successors to each middle vertex. -/
namespace Screening.Layers
open Finset Seat
variable {α β γ : Type}

abbrev World3 (α β γ : Type) := α ⊕ (β ⊕ γ)

def L (a : α) : World3 α β γ := .inl a
def M (b : β) : World3 α β γ := .inr (.inl b)
def R (c : γ) : World3 α β γ := .inr (.inr c)

def weave (f : β → α) (g : β → γ → Prop) : Net (World3 α β γ) where
  col
    | .inl _ => .left
    | .inr (.inl _) => .middle
    | .inr (.inr _) => .right
  route a b c := ∃ i j, g i j ∧ a = L (f i) ∧ b = M i ∧ c = R j
  valid := by
    rintro _ _ _ ⟨i,j,_,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  join := by
    rintro _ _ _ _ _ ⟨i,j,_,rfl,rfl,rfl⟩ ⟨u,v,h,rfl,e,rfl⟩
    simp [M] at e
    subst u
    exact ⟨i,v,h,rfl,rfl,rfl⟩

variable {f : β → α} {g : β → γ → Prop} {b : β} {c : γ}
  {T : Finset (World3 α β γ)}

theorem thread (f : β → α) (h : g b c) :
    (weave f g).route (L (f b)) (M b) (R c) := ⟨b,c,h,rfl,rfl,rfl⟩

theorem weave_cut (h : ∀ i j, g i j → L (f i) ∈ T ∨ M i ∈ T ∨ R j ∈ T) :
    Blocks (weave f g) T := by
  rintro _ _ _ ⟨i,j,m,rfl,rfl,rfl⟩
  exact h _ _ m

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem weave_left [Fintype α] (f : β → α) (h : g b c) :
    Pivotal (weave f g) (Fintype.card α) (L (f b)) := by
  let T : Finset (World3 α β γ) := univ.image L
  have cover : Blocks (weave f g) T := weave_cut fun i _ _ =>
    .inl (mem_image_of_mem L (mem_univ (f i)))
  exact pivotal_of (thread f h) cover (card_image_le.trans card_univ.le)
    (.inl rfl) (.inr (by simp [T,M,L])) (.inr (by simp [T,R,L]))

theorem weave_right [Fintype γ] (f : β → α) (h : g b c) :
    Pivotal (weave f g) (Fintype.card γ) (R c) := by
  let T : Finset (World3 α β γ) := univ.image R
  have cover : Blocks (weave f g) T := weave_cut fun _ j _ =>
    .inr (.inr (mem_image_of_mem R (mem_univ j)))
  exact pivotal_of (thread f h) cover (card_image_le.trans card_univ.le)
    (.inr (by simp [T,L,R])) (.inr (by simp [T,M,R])) (.inl rfl)

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem weave_min [Fintype α] {v : α → β} {w : α → γ}
    (back : ∀ a, f (v a) = a) (next : ∀ a, g (v a) (w a)) (inj : Function.Injective w) :
    Minimum (weave f g) (Fintype.card α) := by
  classical
  let P : α → Seat → World3 α β γ := fun a l => match l with
    | .left => L a
    | .middle => M (v a)
    | .right => R (w a)
  have p : Pack (weave f g) univ P := by
    refine Pack.make ?_ ?_
    · intro i _
      have a := thread f (next i)
      rw [back] at a
      exact a
    intro i _ j _ l e
    cases l <;> simp only [P,L,M,R,Sum.inl.injEq,Sum.inr.injEq] at e
    · exact e
    · exact (Function.LeftInverse.injective back) e
    exact inj e
  let T : Finset (World3 α β γ) := univ.image L
  have cover : Blocks (weave f g) T := weave_cut fun i _ _ =>
    .inl (mem_image_of_mem L (mem_univ (f i)))
  have m := p.minimum cover (le_antisymm card_image_le (p.min_le cover))
  rwa [card_univ] at m

end Screening.Layers
