import Sites
import LiftTree
import Panel
namespace Hex.Honey
open Finset
open scoped Classical

namespace Partition
variable {X Y : Type} [Fintype X] [Fintype Y] (P : Partition X Y)

theorem not_alone [Nonempty X] (t : Y) : ∃ i, t ∈ P.neighbors i := by
  by_contra! fail
  let Z : X ⊕ Y → Prop := fun v => v=.inr t
  have step (e) (m : e ∈ P.incidences) :
      Z ((bip X Y).left e) ↔ Z ((bip X Y).right e) := by
    have n : e.2 ≠ t := fun h => fail _ (h ▸ (P.at_i ..).mpr ((P.inc _).mp m))
    simp [Z,bip,n]
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have k := P.connected.conn Z step (.inr t) (mem_univ _) rfl (.inl x) (mem_univ _)
  contradiction

theorem reaches (i) (h : (P.neighbors i).card < Fintype.card Y) :
    ∃ t ∈ P.neighbors i, ∃ j, j ≠ i ∧ t ∈ P.neighbors j := by
  by_contra! fail
  let Z : X ⊕ Y → Prop := Sum.elim (fun x => x=i) (fun t => t ∈ P.neighbors i)
  have step (e) (m : e ∈ P.incidences) :
      Z ((bip X Y).left e) ↔ Z ((bip X Y).right e) := by
    have t := (P.at_i ..).mpr ((P.inc _).mp m)
    change e.1=i ↔ e.2 ∈ P.neighbors i
    exact ⟨fun g => g ▸ t,fun z => by_contra fun k => fail _ z _ k t⟩
  have all : univ ⊆ P.neighbors i :=
    fun t _ => P.connected.conn Z step (.inl i) (mem_univ _) rfl (.inr t) (mem_univ _)
  exact Nat.not_le.mpr h (card_univ.symm.le.trans (card_le_card all))
end Partition

namespace World
variable (D : World) {b : D.Block} {i : D.Area} {c : Bool}
theorem incident_port [Nonempty D.Area] (m : b ∈ D.starts c) :
    ∃ i, b ∈ D.ports c i := by
  let t : D.Gate := ⟨b,D.inTops.mpr (D.in_gate m)⟩
  obtain ⟨i,h⟩ := D.split.not_alone t
  exact ⟨i,D.atPort.mpr ⟨(D.near i t).mpr h,m⟩⟩

theorem port_cover [Nonempty D.Area] (c) (b : D.Block) :
    b ∈ D.starts c ∨ (∃ i, b ∈ D.ports (!c) i) ∨ (∃ i, b ∈ D.middles i) := by
  by_cases n : b ∈ D.tops
  · rw [← D.both c,mem_union] at n
    exact n.imp_right fun a => .inl (D.incident_port a)
  · exact .inr (.inr (D.middle_cover n))

theorem shared_port (h : 4 < Fintype.card D.Gate) (u : i ∈ D.hubs) :
    (∃ v ∈ D.ports true i, Shares (D.ports true) v) ∨
    (∃ v ∈ D.ports false i, Shares (D.ports false) v) := by
  have x : (D.split.neighbors i).card=4 := (D.atHub.mp u).1
  obtain ⟨t,m,j,n,g⟩ := D.split.reaches i (x.symm ▸ h)
  have f (c) (a : t.val ∈ D.starts c) : ∃ v ∈ D.ports c i, Shares (D.ports c) v := by
    have k := D.atPort.mpr ⟨(D.near i t).mpr m,a⟩
    exact ⟨t.val,k,j,i,n,D.atPort.mpr ⟨(D.near j t).mpr g,a⟩,k⟩
  exact (D.gate t).imp (fun s => f true (mem_minima.mpr s))
    fun s => f false (mem_minima.mpr s)

noncomputable def treeIn : D.Area ⊕ D.Gate → D.Area ⊕ D.Block
  | .inl i => .inl i
  | .inr t => .inr t.val

theorem asTree : ∃ K : Incidence D.Area D.Block, ∀ i, K.touch i =
    (D.split.neighbors i).image Subtype.val := by
  obtain ⟨T,L⟩ := D.split.rooted
  have inj : Function.Injective D.treeIn := by
    intro x y e
    cases x <;> cases y <;> simp [treeIn] at e ⊢
    · exact e
    · exact e
  obtain ⟨U,w⟩ := T.embed _ inj
  let f := fun i => (D.split.neighbors i).image Subtype.val
  have g (i v) (m : v ∈ f i) : U.parent (.inl i)=.inr v ∨ U.parent (.inr v)=.inl i := by
    obtain ⟨t,a,rfl⟩ := mem_image.mp m
    rcases L i t ((D.split.at_i ..).mp a) with e|e
    · exact .inl ((w _).trans (congrArg D.treeIn e))
    · exact .inr ((w _).trans (congrArg D.treeIn e))
  exact ⟨⟨U,f,g⟩,fun _ => rfl⟩
end World
end Hex.Honey
