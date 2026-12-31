import ArcReach

/-! A labelled form of Mantel's bound. Use the independent
neighbourhood of a maximum-degree vertex. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}

def HasStep (E : Finset σ) (f g : σ → ι) (x y : ι) :=
  ∃ e ∈ E, f e = x ∧ g e = y

structure Slim (E : Finset σ) (f g : σ → ι) : Prop where
  inj : ∀ e ∈ E, ∀ d ∈ E, f e = f d → g e = g d → e = d
  asymm : ∀ {x y}, HasStep E f g x y → ¬HasStep E f g y x
  short : ∀ {x y z}, HasStep E f g x y → HasStep E f g y z → ¬HasStep E f g x z
  cycle : ∀ {x y z}, HasStep E f g x y → HasStep E f g y z → ¬HasStep E f g z x

theorem Slim.no_triangle (h : Slim E f g)
    (a : HasStep E f g x y ∨ HasStep E f g y x)
    (b : HasStep E f g x z ∨ HasStep E f g z x)
    (c : HasStep E f g y z) : False := by
  rcases a with u|u <;> rcases b with v|v
  · exact h.short u c v
  · exact h.cycle u c v
  · exact h.short u v c
  · exact h.short c v u

variable [DecidableEq ι]

def side (f g : σ → ι) (x : ι) (e : σ) :=
  if f e = x then g e else f e

def incid (E : Finset σ) (f g : σ → ι) (x : ι) :=
  E.filter fun e => f e = x ∨ g e = x

theorem end_cases (m : e ∈ incid E f g x) :
    e ∈ E ∧ ((f e = x ∧ g e = side f g x e) ∨ (f e = side f g x e ∧ g e = x)) := by
  obtain ⟨me,u⟩ := mem_filter.mp m
  refine ⟨me,?_⟩
  by_cases a : f e = x
  · exact Or.inl ⟨a,by simp [side,a]⟩
  exact Or.inr ⟨by simp [side,a],u.resolve_left a⟩

theorem Slim.inj_side (h : Slim E f g) (x : ι) :
    Set.InjOn (side f g x) ↑(incid E f g x) := by
  intro e he d hd eq
  obtain ⟨a,u⟩ := end_cases he
  obtain ⟨b,v⟩ := end_cases hd
  rw [eq] at u
  rcases u with ⟨i,j⟩|⟨i,j⟩ <;> rcases v with ⟨k,l⟩|⟨k,l⟩
  · exact h.inj e a d b (i.trans k.symm) (j.trans l.symm)
  · exact (h.asymm ⟨e,a,i,j⟩ ⟨d,b,k,l⟩).elim
  · exact (h.asymm ⟨e,a,i,j⟩ ⟨d,b,k,l⟩).elim
  exact h.inj e a d b (i.trans k.symm) (j.trans l.symm)

theorem Slim.quarter (h : Slim E f g) (a : InRange E V f g) :
    4*E.card ≤ V.card^2 := by
  classical
  obtain bot|more := E.eq_empty_or_nonempty
  · simp [bot]
  obtain ⟨e,he⟩ := more
  obtain ⟨u,_,maxu⟩ := exists_max_image V (fun i => (incid E f g i).card)
    ⟨f e,(a e he).1⟩
  let N := (incid E f g u).image (side f g u)
  have cn : N.card = (incid E f g u).card := card_image_of_injOn (h.inj_side u)
  have step (i) (m : i ∈ N) : HasStep E f g u i ∨ HasStep E f g i u := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp m
    obtain ⟨b,v|v⟩ := end_cases hd
    · exact Or.inl ⟨d,b,v⟩
    exact Or.inr ⟨d,b,v⟩
  have sub : N ⊆ V := by
    intro i hi
    rcases step i hi with ⟨d,hd,_,rfl⟩|⟨d,hd,rfl,_⟩
    · exact (a d hd).2
    exact (a d hd).1
  have cover : E ⊆ (V \ N).biUnion (incid E f g) := by
    intro d hd
    obtain ⟨b,c⟩ := a _ hd
    by_cases m : f d ∈ N
    · have k : g d ∉ N := fun q =>
        h.no_triangle (step _ m) (step _ q) ⟨d,hd,rfl,rfl⟩
      exact mem_biUnion.mpr ⟨g d,mem_sdiff.mpr ⟨c,k⟩,mem_filter.mpr ⟨hd,.inr rfl⟩⟩
    exact mem_biUnion.mpr ⟨f d,mem_sdiff.mpr ⟨b,m⟩,mem_filter.mpr ⟨hd,.inl rfl⟩⟩
  have bd : E.card ≤ (V \ N).card*N.card := calc
    _ ≤ ∑ i ∈ V \ N, (incid E f g i).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _i ∈ V \ N, N.card := sum_le_sum fun i hi => cn.symm ▸ maxu i (mem_sdiff.mp hi).1
    _ = _ := by simp
  have count : V.card = (V \ N).card + N.card := (card_sdiff_add_card_eq_card sub).symm
  rw [count]
  rcases le_total (V \ N).card N.card with w|w
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le w
    rw [eq] at bd ⊢
    nlinarith
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le w
  rw [eq] at bd ⊢
  nlinarith

end Screening.Layers
