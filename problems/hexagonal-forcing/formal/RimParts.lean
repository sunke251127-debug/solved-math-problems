import PickSides
import RouteBags

/-! Each chosen exterior chord cuts out its own set of cells. Any two
such sets are disjoint: the rim of an intersection would be in the tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

structure RimParts (A : Finset Pt) (B T : Finset Seg) (f : Seg → Finset Pt) : Prop where
  flat : Flat A
  picked : BoundaryPick A B
  sub : T ⊆ edges A \ B
  tree : net.Good (verts A) T
  eq : T.card+1=(verts A).card
  all_parts : ∀ e ∈ edges A \ T, f e ⊆ A ∧ e ∈ rim (f e) ∧ rim (f e) ⊆ insert e T

theorem Flat.parts (a : Flat A) : ∃ B T f, RimParts A B T f := by
  obtain ⟨B,b⟩ := pick_sides A
  obtain ⟨T,t,g,q⟩ := (b.connected a).spanning (some_vertex a.non)
  obtain ⟨x,m⟩ := some_vertex a.non
  have all (e : Seg) : ∃ S, e ∈ edges A \ T → S ⊆ A ∧ e ∈ rim S ∧ rim S ⊆ insert e T := by
    by_cases d : e ∈ edges A \ T
    · obtain ⟨F,h,c,s⟩ := a.linked.good.chord g m (t.trans sdiff_subset) d
      obtain ⟨S,l,rfl⟩ := a.fill x m h
      exact ⟨S,fun _ => ⟨l,c,s⟩⟩
    exact ⟨∅,fun h => (d h).elim⟩
  choose f h using all
  exact ⟨B,T,f,a,b,t,g,q,h⟩

namespace RimParts
variable {f : Seg → Finset Pt} (a : RimParts A B T f)
include a

theorem parts (e : Seg) (h : e ∈ B) : f e ⊆ A ∧ e ∈ rim (f e) ∧ rim (f e) ⊆ insert e T :=
  a.all_parts e (mem_sdiff.mpr ⟨a.picked.sub h,fun z => (mem_sdiff.mp (a.sub z)).2 h⟩)

theorem disjoint (he : e ∈ B) (hd : d ∈ B) (ne : e ≠ d) : Disjoint (f e) (f d) := by
  obtain ⟨s,_,r⟩ := a.parts _ he
  obtain ⟨u,_,t⟩ := a.parts _ hd
  have b : rim (f e ∩ f d) ⊆ T := by
    intro h m
    by_contra n
    have left (z : h ∈ rim (f e)) := (mem_insert.mp (r z)).resolve_right n
    have right (z : h ∈ rim (f d)) := (mem_insert.mp (t z)).resolve_right n
    have w : h ∈ B := (mem_union.mp (rim_cap m)).elim
      (fun y => (left y).symm ▸ he) (fun y => (right y).symm ▸ hd)
    obtain ⟨j,k⟩ := rim_original (a.picked.border w) s u m
    exact ne ((left j).symm.trans (right k))
  obtain ⟨x,m⟩ := some_vertex a.flat.non
  have q := a.tree.tree_trivial a.eq m (Net.mem_cycles.mpr ⟨b,fun v _ _ => even_rim _ v⟩)
  exact disjoint_iff_inter_eq_empty.mpr (rim_injective (q.trans rim_empty.symm))

theorem count : (edges A \ T).card=A.card ∧ ((edges A \ T) \ B).card=(enclosed A A).card := by
  have sub : B ⊆ edges A \ T := fun e m =>
    mem_sdiff.mpr ⟨a.picked.sub m,fun z => (mem_sdiff.mp (a.sub z)).2 m⟩
  have := a.eq
  have := a.flat.euler
  have := a.picked.count
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset (a.sub.trans sdiff_subset)]
  omega

def pathSet (f : Seg → Finset Pt) (e : Seg) := rim (f e)

theorem routes : net.Routes (edges A) T (pathSet f) := by
  intro e m
  obtain ⟨s,p,r⟩ := a.all_parts e m
  exact ⟨p,a.flat.linked.good.chord_routes a.tree a.eq
    ((rim_sub _).trans (edges_mono s)) p r (even_rim _)⟩

end RimParts
end Hex.Honey
