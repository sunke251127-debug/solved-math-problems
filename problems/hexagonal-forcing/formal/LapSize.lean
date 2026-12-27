import Overlap

/-! Euler accounting for two flat pieces that overlap on a flat,
nontrivial interface and have no other shared vertices. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {P Q R : Patch} {k l h n : ℕ} {i o : V} {c d : Bool} {L : V → Prop}
variable {D A B' : Finset Pt} {S T : Cells} {v : V}

theorem Overlap.size (z : Overlap P Q D) (a : Port P D i) (b : Port Q D i)
    (x : Sized P h) (y : Sized Q n) (e : Flat D) (l : 2 ≤ D.card) :
    Sized (weld P Q D) (h+n-D.card) := by
  obtain ⟨A,rfl,ca,fa⟩ := x
  obtain ⟨T,rfl,ct,ft⟩ := y
  have s : D ⊆ A := by
    intro v w
    have u := a.inside v w
    rwa [ca] at u
  have t : D ⊆ T := by
    intro v w
    have u := b.inside v w
    rwa [ct] at u
  have j : A ∩ T=D := by
    apply Subset.antisymm _ (subset_inter s t)
    intro v u
    exact z.points (by rw [ca]; exact (mem_inter.mp u).1) (by rw [ct]; exact (mem_inter.mp u).2)
  have f := card_union_add_card_inter A T
  rw [j] at f
  refine ⟨A ∪ T,by omega,?_,?_⟩
  · change union P.C Q.C=_
    rw [ca,ct]
    funext u
    simp [union]
  have p : Meets (A ∪ T) := by
    obtain ⟨u,r,v,q,d⟩ := one_lt_card.mp l
    obtain ⟨w,m,g⟩ := e.linked.contact r q d
    exact fa.linked.union ft.linked (s r) (t m) g
  have u : verts A ∩ verts T ⊆ verts D := by
    intro v h
    obtain ⟨w,u⟩ := mem_inter.mp h
    rw [live_repr,← ca] at w
    rw [live_repr,← ct] at u
    exact (live_repr _ _).mpr (z.common w u)
  have v := card_le_card u
  have w := card_le_card (subset_inter (edges_mono s) (edges_mono t))
  apply (flat_iff (fa.non.mono subset_union_left) p).mpr
  apply le_antisymm p.upper
  have va := card_union_add_card_inter (verts A) (verts T)
  have ed := card_union_add_card_inter (edges A) (edges T)
  have := fa.euler
  have := ft.euler
  have := e.euler
  rw [chi,verts_union,edges_union]
  omega

theorem Overlap.port (z : Merge P Q R i) (e : R.C=union P.C Q.C)
    (b : Port Q D o) : Port R D o :=
  ⟨fun u m => by rw [e];exact Or.inr (b.inside u m),b.value,fun h => b.equal (z.split h).2⟩

end Hex.Honey
