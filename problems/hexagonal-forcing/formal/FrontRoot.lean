import FrontMarks
/-! At the root, each surviving coordinate is a mandatory pin. -/
namespace Hex.Frontier
open Finset
open scoped Classical
variable {β : Type} {r : β → β → Prop} {A X I J K S : Finset β} {x y : β} {b : Bool}

variable [Fintype β]

theorem closed_top : Closed r univ I ↔ OrderStates r (bits I) := by
  simp [Closed,OrderStates]
  grind

theorem no_stop (g : Closed r univ I) : ¬stops r univ I x ↔ essential r (bits I) x := by
  have w := closed_top.mp g
  constructor
  · intro n
    by_cases m : bits I x=true
    · refine .inl ⟨m,fun y u e => by_contra (fun t => n ⟨_,mem_univ y,Ne.symm t,?_⟩)⟩
      unfold dir
      rw [if_pos u]
      exact e
    refine .inr ⟨by simp [m],?_⟩
    intro y u e
    have v : bits I y=false := by simpa using u
    by_contra t
    exact n ⟨_,mem_univ y,Ne.symm t,by simp [dir,v];exact e⟩
  rintro (⟨m,b⟩|⟨m,b⟩) ⟨y,_,n,l⟩
  · unfold dir at l
    split at l
    next a => exact n (b _ a l).symm
    next a => exact a (w _ _ l m)
  · unfold dir at l
    split at l
    next a =>
      have := w _ _ l a
      simp [this] at m
    next a => exact n (b _ (by simp [a]) l).symm

theorem open_root (g : Closed r univ I) : openPins r univ univ I=pins r (bits I) := by
  ext x
  simp [openPins,no_stop g]

/-- A concrete sufficient condition for settling coordinates. -/
noncomputable def influence (r : β → β → Prop) (A : Finset β) :=
  univ.filter fun v => ∃ u ∈ A, r u v ∨ r v u

theorem settles_eq (r : β → β → Prop) (A K : Finset β) :
    Settles r A K (K ∩ influence r A) (K \ influence r A).card := by
  have e : K \ (K ∩ influence r A)=K \ influence r A := by ext;simp
  refine ⟨inter_subset_left,by rw [e],?_⟩
  rw [e]
  intro u h v g
  have n := (mem_sdiff.mp g).2
  have f : ¬ (r u v ∨ r v u) :=
    fun a => n (mem_filter.mpr ⟨mem_univ _,_,h,a⟩)
  exact not_or.mp f

end Hex.Frontier
