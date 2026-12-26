import OuterEstimate
/-! Mark toward a root. A hub other than the root has at least one
mark, because its parent terminal has a nearer neighbour. -/
namespace Hex
open Finset
open scoped Classical
variable {C V : Type} [DecidableEq V] [Fintype C] [Nonempty C]

def Favours (F : Finset C) (r : C → ℕ) :=
  ∀ i ∈ F, ∀ j, j ∉ F → r j < r i

theorem lowest (src : C → Finset V) (S : Finset V) (F : Finset C)
    (all : ∀ v ∈ S, ∃ i, v ∈ src i) {r : C → ℕ} (a : Favours F r) :
    ∃ L : Allocation src S F,
      ∀ i v, v ∈ src i → v ∈ S → r (L.own v) ≤ r i := by
  have h (v : V) : ∃ i : C, v ∈ S →
      v ∈ src i ∧ ∀ j, v ∈ src j → r i ≤ r j := by
    by_cases n : v ∈ S
    · obtain ⟨j,t⟩ := all v n
      obtain ⟨u,m,x⟩ := exists_min_image (univ.filter fun i => v ∈ src i) r
        ⟨j,mem_filter.mpr ⟨mem_univ _,t⟩⟩
      exact ⟨u,fun _ => ⟨(mem_filter.mp m).2,fun k z => x k (mem_filter.mpr ⟨mem_univ _,z⟩)⟩⟩
    · exact ⟨Classical.arbitrary C,fun y => (n y).elim⟩
  choose own p using h
  refine ⟨⟨own,fun v m => (p v m).1,?_⟩,fun i v h m => (p v m).2 i h⟩
  intro v m i j h
  exact by_contra fun q => not_lt.mpr ((p v m).2 j h) (a _ i j q)

namespace Honey.Partition
variable {X Y : Type} [Fintype X] [Fintype Y] (P : Partition X Y)
theorem to_root (o : X) :
    ∃ r : X → ℕ, ∀ i, i ≠ o →
      ∃ v ∈ P.neighbors i, ∃ j, v ∈ P.neighbors j ∧ r j < r i := by
  let d := (bip X Y).level P.incidences (.inl o)
  refine ⟨fun x => d (.inl x),?_⟩
  intro i n
  have go (u : X ⊕ Y) (ne : u ≠ .inl o) := Net.predecessor P.connected.conn
    (mem_univ _) (mem_univ _) ne
  obtain ⟨⟨x,v⟩,m,u,l,b⟩ := go (.inl i) (fun e => n (Sum.inl.inj e))
  simp only [Net.Travels,bip,Sum.inl.injEq,reduceCtorEq,false_and,or_false] at l
  obtain ⟨rfl,rfl⟩ := l
  obtain ⟨⟨j,w⟩,a,z,g,k⟩ := go (.inr v) (by simp)
  simp only [Net.Travels,bip,Sum.inr.injEq,reduceCtorEq,false_and,false_or] at g
  obtain ⟨rfl,rfl⟩ := g
  exact ⟨w,(P.at_i x w).mpr ((P.inc (x,w)).mp m),j,(P.at_i j w).mpr ((P.inc (j,w)).mp a),lt_trans k b⟩

theorem prefer_root (F : Finset X) (o : X) :
    ∃ r : X → ℕ, Favours F r ∧ ∀ i ∈ F, i ≠ o →
      ∃ v ∈ P.neighbors i, ∃ j, v ∈ P.neighbors j ∧ r j < r i := by
  obtain ⟨d,t⟩ := P.to_root o
  refine ⟨fun i => if i ∈ F then d i+1 else 0,?_,?_⟩
  · intro i m j n
    simp [m,n]
  intro i m n
  obtain ⟨v,u,j,h,x⟩ := t i n
  refine ⟨v,u,j,h,?_⟩
  simp only [if_pos m]
  split <;> omega

end Honey.Partition
end Hex
