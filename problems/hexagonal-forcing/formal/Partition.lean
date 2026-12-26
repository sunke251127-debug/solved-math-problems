import Pieces
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
namespace Hex.Honey
open Finset
open scoped Classical

structure Partition (X Y : Type) [Fintype X] [Fintype Y] where
  C : Pieces X
  T : Pieces Y
  source : ∀ i, Flat (T.set i)
  dis : Disjoint C.all T.all
  flat : Flat (C.all ∪ T.all)
  positive : ∀ i j, 0 < segs (C.set i) (T.set j) → 0 < joinN (C.set i) (T.set j)

namespace Partition
variable {X Y : Type} [Fintype X] [Fintype Y] (P : Partition X Y)
abbrev total := P.C.all ∪ P.T.all
def adjacent (i : X) (j : Y) := 0 < segs (P.C.set i) (P.T.set j)
def neighbors (i : X) := univ.filter (fun j => 0 < segs (P.C.set i) (P.T.set j))
def incidences := univ.filter (fun z : X × Y => 0 < segs (P.C.set z.1) (P.T.set z.2))

def cells : X ⊕ Y → Finset Pt
  | .inl i => P.C.set i
  | .inr j => P.T.set j

def bip (X Y : Type) : Net (X ⊕ Y) (X × Y) := ⟨fun e => .inl e.1,fun e => .inr e.2⟩
theorem apart (i : X) (j : Y) : Disjoint (P.C.set i) (P.T.set j) :=
  P.dis.mono (P.C.suball _) (P.T.suball _)
theorem adj (i) (j) : P.adjacent i j ↔ ∃ p ∈ P.C.set i, ∃ q ∈ P.T.set j, Adj p q :=
  adjacent_segs (P.apart ..)
theorem at_i (i j) : j ∈ P.neighbors i ↔ P.adjacent i j := by simp [neighbors,adjacent]
theorem inc (e : X × Y) : e ∈ P.incidences ↔ P.adjacent e.1 e.2 := by
  simp [incidences,adjacent]
theorem here (w) : (P.cells w).Nonempty := by
  cases w with
  | inl i => exact P.C.non i
  | inr j => exact P.T.non j

theorem sub (w) : P.cells w ⊆ P.total := by
  cases w with
  | inl i => exact (P.C.suball i).trans subset_union_left
  | inr j => exact (P.T.suball j).trans subset_union_right
theorem cover {p} (m : p ∈ P.total) : ∃ w, p ∈ P.cells w := by
  rcases mem_union.mp m with a|a
  · obtain ⟨i,g⟩ := P.C.at_all.mp a
    exact ⟨.inl i,g⟩
  · obtain ⟨j,g⟩ := P.T.at_all.mp a
    exact ⟨.inr j,g⟩

theorem eq {p u v} (a : p ∈ P.cells u) (b : p ∈ P.cells v) : u=v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact congrArg Sum.inl (P.C.unique_cell a b)
    | inr j => exact (disjoint_left.mp (P.apart i j) a b).elim
  | inr i =>
    cases v with
    | inl j => exact (disjoint_left.mp (P.apart j i) b a).elim
    | inr j => exact congrArg Sum.inr (P.T.unique_cell a b)

theorem lift_prop {Z : X ⊕ Y → Prop}
    (g : ∀ i j, P.adjacent i j → (Z (.inl i) ↔ Z (.inr j)))
    {p q u v} (a : p ∈ P.cells u) (b : q ∈ P.cells v) (t : Adj p q) : Z u ↔ Z v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => rw [P.C.unique_adj (x:=i) (y:=j) a b t]
    | inr j => exact g i j ((P.adj ..).mpr ⟨p,a,q,b,t⟩)
  | inr i =>
    cases v with
    | inl j => exact (g j i ((P.adj ..).mpr ⟨q,b,p,a,t.symm⟩)).symm
    | inr j => rw [P.T.unique_adj (x:=i) (y:=j) a b t]

theorem connected : (bip X Y).Good univ P.incidences := by
  refine ⟨fun e _ => ⟨mem_univ _,mem_univ _,by simp [bip]⟩,?_⟩
  intro Z g u _ a v _
  obtain ⟨p,m⟩ := P.here u
  obtain ⟨q,n⟩ := P.here v
  have c (i j) (x : P.adjacent i j) : Z (.inl i) ↔ Z (.inr j) :=
    g (i,j) ((P.inc _).mpr x)
  have d : ∃ w, q ∈ P.cells w ∧ Z w := by
    refine P.flat.linked (fun r => ∃ w, r ∈ P.cells w ∧ Z w) ?_ p (P.sub u m)
      ⟨u,m,a⟩ q (P.sub v n)
    rintro l _ r h t ⟨w,k,z⟩
    obtain ⟨w',g⟩ := P.cover h
    exact ⟨w',g,(P.lift_prop c k g t).mp z⟩
  obtain ⟨w,t,z⟩ := d
  exact P.eq t n ▸ z

include P in
theorem has_point : (univ : Finset (X ⊕ Y)).Nonempty := by
  obtain ⟨p,m⟩ := P.flat.non
  obtain ⟨w,_⟩ := P.cover m
  exact ⟨w,mem_univ _⟩

theorem incident_count :
    P.incidences.card=∑ i : X, (P.neighbors i).card := by
  have h : Set.MapsTo (Prod.fst : X × Y → X) (P.incidences : Set (X × Y)) (↑(univ : Finset X)) := by
    intro e _
    exact mem_univ e.1
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun i _ => ?_
  refine card_bij' (fun e _ => e.2) (fun j _ => (i,j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨m,rfl⟩ := mem_filter.mp h
    exact (P.at_i _ _).mpr ((P.inc _).mp m)
  · intro j m
    exact mem_filter.mpr ⟨(P.inc _).mpr ((P.at_i i j).mp m),rfl⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨_,rfl⟩ := mem_filter.mp h
    rfl
end Partition
end Hex.Honey
