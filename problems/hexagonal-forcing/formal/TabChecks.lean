import LapSize
import Bending
/-! Check two-cell ports and disallow contacts outside the specified cut. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

structure Tab where
  p : Pt
  q : Pt

namespace Tab
variable (a : Tab)
def cells := ({a.p,a.q} : Finset Pt)
def node := B a.p
def correct := Adj a.p a.q ∧ a.p ≠ a.q ∧ chi a.cells=1

theorem flat (h : a.correct) : Flat a.cells :=
  (flat_iff (insert_nonempty _ _) ((flat_one a.q).linked.add (mem_singleton_self _) h.1.symm)).mpr h.2.2

theorem size (h : a.correct) : a.cells.card=2 := by simp [cells,h.2.1]

theorem here : Live (areaOf a.cells) a.node :=
  black (q:=a.p) ⟨a.p,mem_insert_self ..,1,by simp [offsets],by simp [offsets]⟩

theorem at_key {w} : Live (areaOf a.cells) w ↔ w ∈ verts a.cells := (live_repr ..).symm

end Tab

def WithinBand (C : Cells) (E : Pt → Prop) := ∀ p, C p → E p

namespace Layout
variable (T : Layout h)
def Fits (E : Pt → Prop) := ∀ i, E (T.cell i)
def contacts (E : Pt → Prop) (D : Finset Pt) := ∀ i, T.cell i ∉ D →
  ¬ E (T.cell i) ∧ ∀ d : I, E (T.cell i+dir d) → T.cell i+dir d ∈ D

theorem band {E} (a : T.Fits E) : WithinBand T.inside E := by
  rintro _ ⟨i,rfl⟩
  exact a i

theorem joined {E} (a : T.contacts E D) (b : WithinBand P.C E)
    (c : Q.C=T.inside) : Overlap P Q D := by
  constructor
  · intro p m w
    rw [c] at w
    obtain ⟨i,rfl⟩ := w
    by_contra h
    exact (a i h).1 (b _ m)
  intro z l r
  have use {S} (y : Live S z) : ∃ p, S p ∧ z ∈ corners p := by
    obtain ⟨u,v,⟨p,m,d,e⟩,w⟩ := y
    refine ⟨p,m,?_⟩
    rw [← verts_one,live_repr]
    exact ⟨u,v,⟨p,mem_singleton_self _,d,e⟩,w⟩
  obtain ⟨p,x,s⟩ := use l
  obtain ⟨q,y,t⟩ := use r
  rw [c] at y
  obtain ⟨j,rfl⟩ := y
  apply (live_repr D z).mp
  by_cases w : T.cell j ∈ D
  · exact mem_verts.mpr ⟨_,w,t⟩
  rcases share_corner t s with rfl|⟨d,rfl⟩
  · exact ((a j w).1 (b _ x)).elim
  exact mem_verts.mpr ⟨_,(a j w).2 d (b _ x),s⟩

end Layout
namespace QuotientData
variable {m d : ℕ} (T : QuotientData h n m d) (a : Tab)

def checkPort : Prop :=
  (∀ u ∈ a.cells, ∃ j, T.cell j=u) ∧
  ∀ x ∈ verts a.cells, T.block x=T.block a.node

def closedPort : Prop :=
  ∀ j, B (T.pt j true) ∈ verts a.cells ↔ W (T.pt j false) ∈ verts a.cells

theorem match_closed (b : T.closedPort a) : Sealed T.patch a.cells := by
  rintro _ _ ⟨j,rfl,rfl⟩
  rw [a.at_key,a.at_key]
  exact b j

theorem port (x : T.Good) (q : T.checkPort a) : Port T.patch a.cells a.node := by
  have l : Live T.inside a.node := a.here.widen (S:=areaOf a.cells) q.1
  refine ⟨q.1,a.here,?_⟩
  intro f h w g
  obtain ⟨b,_,e⟩ := T.read x f h
  rw [e w (g.widen (S:=areaOf a.cells) q.1),e a.node l,q.2 _ (a.at_key.mp g)]

end QuotientData
end Hex.Honey
