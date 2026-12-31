import ArcTriangle
import ArcTrees

/-! Projection to component representatives preserves indispensability. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}

variable [DecidableEq ι] {r : ι → ι}

def cross (E : Finset σ) (f g : σ → ι) (r : ι → ι) :=
  E.filter (fun e => r (f e) ≠ r (g e))

theorem Roots.step (h : Roots E V f g r) (a : InRange E V f g)
    (m : e ∈ cross E f g r) :
    Walk E f g (r (f e)) (r (g e)) ∧ ¬Walk E f g (r (g e)) (r (f e)) := by
  obtain ⟨u,v⟩ := mem_filter.mp m
  have w : Walk E f g (f e) (g e) := Walk.arc u
  have p := h.tie _ (a e u).1
  have q := h.tie _ (a e u).2
  exact ⟨(p.2.trans w).trans q.1,fun c =>
    v (h.same _ (a e u).1 _ (a e u).2 ⟨w,(q.1.trans c).trans p.2⟩)⟩

theorem Roots.goes (h : Roots E V f g r) (a : InRange E V f g)
    (s : HasStep (cross E f g r) (r ∘ f) (r ∘ g) x y) :
    Walk E f g x y ∧ ¬Walk E f g y x := by
  obtain ⟨e,m,rfl,rfl⟩ := s
  exact h.step a m

variable [DecidableEq σ]

theorem Roots.needed (h : Roots E V f g r) (a : InRange E V f g)
    (b : Needed E f g) :
    Needed (cross E f g r) (r ∘ f) (r ∘ g) := by
  intro e m p
  obtain ⟨u,v⟩ := mem_filter.mp m
  have ext : ¬ Tied E f g (f e) (g e) := fun t => v (h.same _ (a e u).1 _ (a e u).2 t)
  have conn (d) (s : d ∈ (cross E f g r).erase e) :
      Walk (E.erase e) f g (r (f d)) (r (g d)) := by
    obtain ⟨ne,cs⟩ := mem_erase.mp s
    have md := (mem_filter.mp cs).1
    exact (((h.tie _ (a _ md).1).swap.delete ext).trans
      (Walk.arc (mem_erase.mpr ⟨ne,md⟩))).trans ((h.tie _ (a _ md).2).delete ext)
  apply b _ u
  have path : Walk (E.erase e) f g (f e) (r (g e)) :=
    p (Walk (E.erase e) f g (f e)) (fun d s t => t.trans (conn d s))
      ((h.tie _ (a _ u).1).delete ext)
  exact path.trans ((h.tie _ (a _ u).2).swap.delete ext)

omit [DecidableEq ι] in
theorem Needed.unique (b : Needed E f g) (i : e ∈ E) (j : d ∈ E)
    (p : f e = f d) (q : g e = g d) : e = d := by
  by_contra w
  apply b e i
  rw [p,q]
  exact Walk.arc (mem_erase.mpr ⟨Ne.symm w,j⟩)

omit [DecidableEq ι] in
theorem Needed.distinct (b : Needed E f g) (m : e ∈ E) :
    f e ≠ g e := by
  intro eq
  apply b e m
  rw [eq]
  exact Walk.self _

omit [DecidableEq ι] in
theorem Needed.no_skip (b : Needed E f g)
    (p : HasStep E f g x y) (q : HasStep E f g y z) (c : HasStep E f g x z) : False := by
  obtain ⟨e,m,rfl,rfl⟩ := c
  obtain ⟨d,j,u,rfl⟩ := p
  obtain ⟨k,l,v,w⟩ := q
  have ne : d ≠ e := by
    intro e'
    subst d
    exact b.distinct l (v.trans w.symm)
  have nk : k ≠ e := by
    intro e'
    subst k
    exact b.distinct j (u.trans v)
  have left : Walk (E.erase e) f g (f d) (g d) := Walk.arc (mem_erase.mpr ⟨ne,j⟩)
  have right : Walk (E.erase e) f g (f k) (g k) := Walk.arc (mem_erase.mpr ⟨nk,l⟩)
  rw [v,w] at right
  rw [u] at left
  exact b _ m (left.trans right)

theorem Roots.external (h : Roots E V f g r) (a : InRange E V f g)
    (b : Needed E f g) : 4*(cross E f g r).card ≤ (V.image r).card^2 := by
  have n := h.needed a b
  have s : Slim (cross E f g r) (r ∘ f) (r ∘ g) := by
    refine ⟨fun _ i _ j => n.unique i j,?_,fun p q => n.no_skip p q,?_⟩
    · intro x y u v
      exact (h.goes a u).2 (h.goes a v).1
    intro x y z u v w
    exact (h.goes a w).2 ((h.goes a u).1.trans (h.goes a v).1)
  apply s.quarter
  intro e m
  have k := a e (mem_filter.mp m).1
  exact ⟨mem_image_of_mem _ k.1,mem_image_of_mem _ k.2⟩

theorem Roots.arcs (h : Roots E V f g r) (a : InRange E V f g)
    (b : Needed E f g) :
    4*E.card + 8*(V.image r).card ≤ 8*V.card + (V.image r).card^2 := by
  have u := h.internal a b
  have v := h.external a b
  have w := card_filter_add_card_filter_not (s := E) (fun e => r (f e) = r (g e))
  unfold cross at v
  change 4*(E.filter fun e => ¬r (f e) = r (g e)).card ≤ _ at v
  omega

end Screening.Layers
