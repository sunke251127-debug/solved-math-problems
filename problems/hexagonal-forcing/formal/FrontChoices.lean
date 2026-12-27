import Extrema

/-! Exact recurrence for the forcing spectrum of a finite order.
An assignment is the set of coordinates at which it takes the value one.
Only the order induced on the unassigned set A is used in a subproblem. -/
namespace Hex.Frontier
open Finset
open scoped Classical
variable {β : Type} {r : β → β → Prop} {A X I J K S : Finset β} {x y : β} {b : Bool}

def Closed (r : β → β → Prop) (A I : Finset β) :=
  I ⊆ A ∧ ∀ u ∈ I, ∀ v ∈ A, r u v → v ∈ I

noncomputable def choices (r : β → β → Prop) (A : Finset β) :=
  A.powerset.filter (Closed r A)

theorem in_choices : I ∈ choices r A ↔ Closed r A I :=
  ⟨fun v => (mem_filter.mp v).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩

def dir (r : β → β → Prop) (x : β) (b : Bool) (y : β) : Prop :=
  if b then r x y else r y x

noncomputable def freed (r : β → β → Prop) (A : Finset β) (x : β) (b : Bool) :=
  A.filter fun y => ¬dir r x b y

noncomputable def fill (r : β → β → Prop) (A : Finset β) (x : β) (b : Bool) (J : Finset β) :=
  if b then J ∪ (A \ freed r A x b) else J

theorem free_iff : y ∈ freed r A x b ↔ y ∈ A ∧ ¬dir r x b y := mem_filter

theorem fresh (h : OrderLaw r) (x : β) (b : Bool) : x ∉ freed r A x b := by
  simp only [free_iff,dir]
  cases b <;> simp [h.refl]

theorem fill_ok (h : OrderLaw r) (g : Closed r (freed r A x b) J) :
    Closed r A (fill r A x b J) := by
  have u := g.1.trans (filter_subset _ _)
  cases b
  · simp only [fill,Bool.false_eq_true,if_false]
    refine ⟨u,fun y a z m e => g.2 _ a z (free_iff.mpr ⟨m,?_⟩) e⟩
    exact fun t => (free_iff.mp (g.1 a)).2 (h.trans _ _ _ e t)
  simp only [fill,if_true]
  refine ⟨union_subset u sdiff_subset,fun y a z m e => ?_⟩
  by_cases n : z ∈ freed r A x true
  · have r' : ¬r x z := (free_iff.mp n).2
    rcases mem_union.mp a with v|v
    · exact mem_union_left _ (g.2 _ v _ n e)
    obtain ⟨p,k⟩ := mem_sdiff.mp v
    exact (k (free_iff.mpr ⟨p,fun l => r' (h.trans _ _ _ l e)⟩)).elim
  exact mem_union_right _ (mem_sdiff.mpr ⟨m,n⟩)

theorem fill_contains (h : OrderLaw r) (m : x ∈ A)
    (g : Closed r (freed r A x b) J) : x ∈ fill r A x b J ↔ b=true := by
  cases b
  · simp [fill,show x ∉ J from fun a => fresh h _ _ (g.1 a)]
  · exact iff_of_true (mem_union_right _ (mem_sdiff.mpr ⟨m,fresh h _ _⟩)) rfl

theorem restrict_ok (g : Closed r A I) (x : β) (b : Bool) :
    Closed r (freed r A x b) (I ∩ freed r A x b) := by
  refine ⟨inter_subset_right,fun u m v n l =>
    mem_inter.mpr ⟨g.2 u (mem_inter.mp m).1 v (free_iff.mp n).1 l,n⟩⟩

theorem restrict_fill (g : Closed r (freed r A x b) J) :
    fill r A x b J ∩ freed r A x b=J := by
  ext v
  have t := g.1
  simp only [fill,mem_inter]
  split
  · simp only [mem_union,mem_sdiff]
    exact ⟨fun ⟨u,w⟩ => u.resolve_right (fun y => y.2 w),fun k => ⟨.inl k,t k⟩⟩
  exact and_iff_left_of_imp (fun u => t u)

theorem fill_restrict (g : Closed r A I) (q : x ∈ A) (p : x ∈ I ↔ b=true) :
    fill r A x b (I ∩ freed r A x b)=I := by
  ext v
  cases b
  · have n : x ∉ I := fun m => Bool.false_ne_true (p.mp m)
    simp only [fill,Bool.false_eq_true,if_false,mem_inter]
    exact ⟨And.left,fun a => ⟨a,free_iff.mpr ⟨g.1 a,fun t => n (g.2 _ a x q t)⟩⟩⟩
  have n := p.mpr rfl
  simp only [fill,if_true,mem_union,mem_inter,mem_sdiff,free_iff]
  constructor
  · rintro (⟨m,_⟩|⟨u,v⟩)
    · exact m
    exact g.2 _ n _ u (by_contra (fun e => v ⟨u,e⟩))
  intro m
  exact (em (dir r x true v)).elim (fun w => .inr ⟨g.1 m,fun y => y.2 w⟩)
    (fun w => .inl ⟨m,g.1 m,w⟩)

end Hex.Frontier
