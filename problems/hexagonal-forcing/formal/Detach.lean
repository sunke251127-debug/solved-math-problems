import LeafReal

/-! Separation lemmas for the pieces retained after removing a common
visible pair. These hold without prescribing a particular room shape. -/
namespace Hex.Honey
open Finset

def Apart (A B : Finset Pt) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, ¬(p=q ∨ Adj p q)

namespace Apart
variable {A B C : Finset Pt} {c : Bool}

theorem disj (a : Apart A B) : Disjoint A B :=
  disjoint_left.mpr fun _ m n => a _ m _ n (.inl rfl)

theorem symm (a : Apart A B) : Apart B A :=
  fun _ y _ x g => a _ x _ y (g.imp Eq.symm Adj.symm)

theorem add (a : Apart A B) (d : Apart A C) : Apart A (B ∪ C) :=
  fun _ x _ y => (mem_union.mp y).elim (fun b => a _ x _ b) (fun b => d _ x _ b)

theorem sub (a : Apart A B) (h : C ⊆ A) : Apart C B :=
  fun _ x => a _ (h x)

theorem back (F : Chart c) (z : Apart (A.image F.f) (B.image F.f)) : Apart A B :=
  fun _ x _ y h => z _ (mem_image_of_mem _ x) _ (mem_image_of_mem _ y)
    (h.imp (congrArg F.f) F.adj)
end Apart

theorem overlap_corner {p q : Pt} (a : p=q ∨ Adj p q) :
    ∃ v, v ∈ corners p ∧ v ∈ corners q := by
  rcases a with rfl|a
  · exact ⟨_,has_corner p 0,has_corner p 0⟩
  exact a.common

namespace World
open scoped Classical
variable (D : World) {i j l : D.Area} {t u : D.Gate} {p q : Pt} {v : V}

theorem body_off (x : p ∈ D.branchBody i t) : p ∉ D.room t.val := by
  obtain ⟨m,a⟩ := mem_sdiff.mp x
  intro z
  rcases mem_union.mp m with b|b
  · exact disjoint_left.mp (D.diff i t) b z
  obtain ⟨u,_,e⟩ := (D.sector i).in_visible.mp b
  have f : t=u := D.terminals.unique_cell z (mem_filter.mp e).1
  exact a (f.symm ▸ e)

theorem body_label (x : p ∈ D.branchBody i t) (y : v ∈ corners p) :
    D.lab v ∈ D.sites i := D.clip_label (mem_verts.mpr ⟨_,(mem_sdiff.mp x).1,y⟩)

theorem body_at_gate (x : p ∈ D.branchBody i t) (y : v ∈ corners p)
    (w : D.lab v=t.val) : p ∈ i.val ∧ p ∈ contact i.val (D.room t.val) := by
  have b : p ∈ i.val := by
    rcases mem_union.mp (mem_sdiff.mp x).1 with m|m
    · exact m
    obtain ⟨u,_,e⟩ := (D.sector i).in_visible.mp m
    have f : p ∈ D.room u.val := (mem_filter.mp e).1
    have g := (D.room_label f y).symm.trans w
    exact (D.body_off x (g ▸ f)).elim
  obtain ⟨q,m,r,_⟩ := D.end_near (D.gate t)
    (D.labelled.mpr ⟨D.site_sub i (mem_verts.mpr ⟨_,b,y⟩),w⟩) y (D.body_off x)
  exact ⟨b,in_contact.mpr ⟨b,q,m,r⟩⟩

theorem body_free {F : Chart (D.hue t.val)} (h : (D.sector i).Compact)
    (r : D.Dock i t F) :
    Apart (D.branchBody i t \ {F.f 0}) (D.room t.val) := by
  intro p x q m e
  obtain ⟨v,y,z⟩ := overlap_corner e
  obtain ⟨w,a⟩ := mem_sdiff.mp x
  exact a (mem_singleton.mpr ((D.sector i).unique_touch h
    (D.body_at_gate w y (D.room_label m z)).2 ((D.sector i).tag_eq.mpr ⟨r.pos,r.tag⟩)))

theorem body_back : Apart (D.branchBody i t) (D.room t.val \ (D.sector i).sight t) := by
  intro p x q g e
  obtain ⟨m,a⟩ := mem_sdiff.mp g
  obtain ⟨v,y,z⟩ := overlap_corner e
  have w := (D.body_at_gate x y (D.room_label m z)).1
  exact a (in_contact.mpr ⟨m,p,w,(e.resolve_left (fun u => D.body_off x (u.symm ▸ m))).symm⟩)

theorem body_separated (n : i ≠ j) (a : t ∈ D.split.neighbors i)
    (b : t ∈ D.split.neighbors j) : Apart (D.branchBody i t) (D.branchBody j t) := by
  intro p x q g e
  obtain ⟨v,y,z⟩ := overlap_corner e
  have r := D.twice_seen n a b (D.body_label x y) (D.body_label g z)
  have s := (D.body_at_gate x y r).1
  have w := (D.body_at_gate g z r).1
  rcases e with rfl|e
  · exact n ((regions D.rest).unique_cell s w)
  exact n ((regions D.rest).unique_adj s w e)

end World
end Hex.Honey