import CommonDisk

/-! The old matching on the common interface may be discarded even
if the new one does not restrict to a matching on that interface. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

def overlay (P Q : Patch) (U : Finset V) : Patch :=
  ⟨union P.C Q.C,fun p q => (P.M p q ∧ B p ∉ U) ∨ Q.M p q⟩

def Held (P : Patch) (U : Finset V) :=
  ∀ p q, P.M p q → (B p ∈ U ↔ W q ∈ U)

def UniformOn (P : Patch) (U : Finset V) :=
  ∀ f, Legal P f → ∀ v ∈ U, ∀ w ∈ U, f v=f w

structure OverlapAt (P Q : Patch) (U : Finset V) : Prop where
  lp : Perfect P
  rp : Perfect Q
  common : ∀ v, Live P.C v ∧ Live Q.C v ↔ v ∈ U
  held : Held P U
  same : UniformOn Q U

theorem CommonDisk.overlap_at (a : CommonDisk A D S)
    (p : P.C=areaOf A) (q : Q.C=areaOf D) (lp : Perfect P) (rp : Perfect Q)
    (h : Held P (verts S)) (u : UniformOn Q (verts S)) :
    OverlapAt P Q (verts S) := by
  refine ⟨lp,rp,fun v => ?_,h,u⟩
  rw [p,q,← live_repr,← live_repr,← mem_inter,a.points]

theorem overlay_cells (p : P.C=areaOf A) (q : Q.C=areaOf D) :
    (overlay P Q U).C=areaOf (A ∪ D) := by
  funext z
  change (P.C z ∨ Q.C z) = (z ∈ A ∪ D)
  rw [p,q]
  exact propext mem_union.symm

namespace OverlapAt

theorem legal (a : OverlapAt P Q U) : Legal (overlay P Q U) f ↔ Legal P f ∧ Legal Q f := by
  refine ⟨fun s => ⟨⟨fun p q e => s.1 p q (edge_union.mpr (.inl e)),?_⟩,
    fun p q e => s.1 p q (edge_union.mpr (.inr e)),fun p q m => s.2 p q (.inr m)⟩,?_⟩
  · intro p q m
    by_cases t : B p ∈ U
    · have h : Legal Q f := ⟨fun i j e => s.1 i j (edge_union.mpr (.inr e)),
        fun i j b => s.2 i j (.inr b)⟩
      exact a.same f h _ t _ ((a.held p q m).mp t)
    exact s.2 p q (.inl ⟨m,t⟩)
  rintro ⟨x,y⟩
  exact ⟨fun p q e => (edge_union.mp e).elim (x.1 _ _) (y.1 _ _),
    fun p q m => m.elim (fun w => x.2 p q w.1) (y.2 p q)⟩

theorem perfect (a : OverlapAt P Q U) : Perfect (overlay P Q U) := by
  have left {p q r} (m : P.M p q ∧ B p ∉ U) (n : Q.M p r) : False :=
    m.2 ((a.common _).mp ⟨black (a.lp.adjacent _ _ m.1),black (a.rp.adjacent _ _ n)⟩)
  have right {p q r} (m : P.M p q ∧ B p ∉ U) (n : Q.M r q) : False :=
    m.2 ((a.held _ _ m.1).mpr ((a.common _).mp
      ⟨white (a.lp.adjacent _ _ m.1),white (a.rp.adjacent _ _ n)⟩))
  refine ⟨fun p q h => edge_union.mpr (h.imp (fun m => a.lp.adjacent _ _ m.1)
    (a.rp.adjacent _ _)),?_,?_,?_⟩
  · intro p q e
    rcases edge_union.mp e with e|e
    · obtain ⟨⟨r,m⟩,⟨s,n⟩⟩ := a.lp.cover _ _ e
      constructor
      · by_cases t : B p ∈ U
        · have d := ((a.common _).mpr t).2
          obtain ⟨x,y,u,w⟩ := d
          have h : p=x := by simpa [B,W] using w
          obtain ⟨z,v⟩ := (a.rp.cover x y u).1
          exact ⟨z,.inr (h.symm ▸ v)⟩
        exact ⟨r,.inl ⟨m,t⟩⟩
      by_cases t : W q ∈ U
      · obtain ⟨x,y,u,w⟩ := ((a.common _).mpr t).2
        have h : q=y := by simpa [B,W] using w
        obtain ⟨z,v⟩ := (a.rp.cover x y u).2
        exact ⟨z,.inr (h.symm ▸ v)⟩
      exact ⟨s,.inl ⟨n,fun b => t ((a.held _ _ n).mp b)⟩⟩
    obtain ⟨⟨r,m⟩,⟨s,n⟩⟩ := a.rp.cover _ _ e
    exact ⟨⟨r,.inr m⟩,⟨s,.inr n⟩⟩
  · rintro p q r (m|m) (n|n)
    · exact a.lp.left _ _ _ m.1 n.1
    · exact (left m n).elim
    · exact (left n m).elim
    exact a.rp.left _ _ _ m n
  rintro p r q (m|m) (n|n)
  · exact a.lp.right _ _ _ m.1 n.1
  · exact (right m n).elim
  · exact (right n m).elim
  exact a.rp.right _ _ _ m n

end OverlapAt
end Hex.Honey
