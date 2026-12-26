import Orbit
import Border

/-! Combinatorial disk condition: nonempty edge-connected cell set with
Euler characteristic one. This is checked via the actual vertices and edges. -/
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {p q : Pt} {v : V}
def chi (A : Finset Pt) : ℤ := (A.card:ℤ)+(verts A).card-(edges A).card

structure Flat (A : Finset Pt) : Prop where
  non : A.Nonempty
  linked : Meets A
  euler : A.card + (verts A).card = (edges A).card+1

theorem flat_iff (a : A.Nonempty) (m : Meets A) : Flat A ↔ chi A=1 := by
  unfold chi
  exact ⟨fun h => by have := h.euler; omega,fun h => ⟨a,m,by omega⟩⟩

theorem cellular (m : Meets A) (a : A.Nonempty) :
    net.Complex (verts A) (edges A) A rim :=
  ⟨m.good,some_vertex a,rim_injective,
    fun D sub => (rim_sub D).trans (edges_mono sub),fun _ _ => even_rim _⟩

theorem Meets.upper (m : Meets A) : chi A ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp [chi,verts,edges]
  have := (cellular m h).bound
  unfold chi; omega

theorem Flat.fill (h : Flat A) (v : V) (m : v ∈ verts A) {D : Finset Seg}
    (hd : D ∈ net.cycles (verts A) (edges A) v) : ∃ L ⊆ A, rim L=D :=
  ((cellular h.linked h.non).exact_iff m).mp h.euler D hd

theorem Meets.add (a : Meets A) (m : p ∈ A) (g : Adj p q) : Meets (insert q A) := by
  intro P h u hu yes v hv
  have ia (z) (mz : z ∈ A) : z ∈ insert q A := mem_insert_of_mem mz
  have base : P p := by
    rcases mem_insert.mp hu with rfl|ma
    · exact h u hu p (ia _ m) g.symm yes
    · exact a P (fun s f t d => h s (ia _ f) t (ia _ d)) u ma yes p m
  rcases mem_insert.mp hv with rfl|ma
  · exact h p (ia _ m) v hv g base
  · exact a P (fun s f t d => h s (ia _ f) t (ia _ d)) p m base v ma

theorem Meets.union (a : Meets A) (d : Meets D) (m : p ∈ A) (n : q ∈ D)
    (g : Adj p q) : Meets (A ∪ D) := by
  intro P h u hu yes v hv
  have im (z) (mz : z ∈ A) := mem_union_left D mz
  have dm (z) (mz : z ∈ D) := mem_union_right A mz
  have ap := a P (fun s f t e => h s (im _ f) t (im _ e))
  have dp := d P (fun s f t e => h s (dm _ f) t (dm _ e))
  have base : P p :=
    (mem_union.mp hu).elim (fun t => ap _ t yes _ m)
      (fun t => h q (dm _ n) p (im _ m) g.symm (dp u t yes q n))
  exact (mem_union.mp hv).elim (ap p m base v)
    (dp q n (h p (im _ m) q (dm _ n) g base) v)

theorem Meets.contact (m : Meets A) (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) :
    ∃ b ∈ A, Adj p b := by
  by_contra! h
  exact ne (m (fun x => p=x) (by
    intro a ha b hb t u
    exact (h _ hb (u.symm ▸ t)).elim) p hp rfl q hq)

theorem Meets.constant {α : Type} {f : Pt → α} (m : Meets A)
    (h : ∀ a ∈ A, ∀ b ∈ A, Adj a b → f a=f b) (hp : p ∈ A) (hq : q ∈ A) :
    f p = f q :=
  m (fun b => f p=f b) (fun a ha b hb t z => z.trans (h a ha b hb t)) p hp rfl q hq
end Hex.Honey
