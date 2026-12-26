import OuterWheel

/-! At equality each four-terminal switch needs at least one shared
port of each colour. In fact, each colour has a port shared with a
region that is not itself a switch. -/
namespace Hex
open Finset
open scoped Classical

namespace Panel
variable {C V : Type} [DecidableEq V] {r : V → V → Prop}
    (P : Panel C V r) {k : ℕ} {i : C}

theorem needs_neighbour (l : Lower (OrderStates r) k) (m : P.S.card=k)
    (h : i ∈ P.hubs) (u : ∃ v ∈ P.snk i, Shares P.snk v) :
    ∃ v ∈ P.src i, ∃ j, j ∉ P.hubs ∧ v ∈ P.src j := by
  by_contra! n
  have a : P.Plan {i} := by
    refine ⟨singleton_subset_iff.mpr h,?_,fun j g => mem_singleton.mp g ▸ u⟩
    intro t e v b j g
    rw [mem_singleton.mp e] at b
    exact ⟨by_contra (fun z => n v b j z g),fun x =>
      (mem_singleton.mp x).trans (mem_singleton.mp e).symm⟩
  have := apply_switch a l
  rw [card_singleton,m] at this
  omega
end Panel

namespace Honey.World
variable (D : World) {k : ℕ}
noncomputable def centres := (Honey.enclosed D.A D.A).card
noncomputable def adjacentAreas (t : D.Gate) :=
  univ.filter (fun i => t ∈ D.split.neighbors i)
noncomputable def joint (i : D.Area) :=
  (D.split.neighbors i).filter (fun t => 2 ≤ D.numRegion t)

theorem at_joint {i : D.Area} {t : D.Gate} :
    t ∈ D.joint i ↔ t ∈ D.split.neighbors i ∧ 2 ≤ D.numRegion t := mem_filter

theorem at_area {i : D.Area} {t : D.Gate} :
    i ∈ D.adjacentAreas t ↔ t ∈ D.split.neighbors i := by simp [adjacentAreas]

theorem area_card (t : D.Gate) : (D.adjacentAreas t).card=D.numRegion t := by
  rw [adjacentAreas,count_sum,numRegion]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [D.split.at_i]
  by_cases a : D.split.adjacent i t
  · rw [if_pos a,if_pos (show 0 < segs i.val (D.room t.val) from a)]
  · rw [if_neg a,if_neg (show ¬ 0 < segs i.val (D.room t.val) from a)]

theorem area_pos [Nonempty D.Area] (t : D.Gate) : 0 < D.numRegion t := by
  obtain ⟨i,h⟩ := D.split.not_alone t
  rw [← D.area_card]
  exact card_pos.mpr ⟨i,D.at_area.mpr h⟩

theorem shares_joint {c : Bool} {i : D.Area}
    (v : D.Block) (a : v ∈ D.ports c i) (h : Shares (D.ports c) v) :
    ∃ t ∈ D.joint i, t.val ∈ D.starts c := by
  obtain ⟨u,m⟩ := D.atPort.mp a
  let t : D.Gate := ⟨v,D.inTops.mpr (D.in_gate m)⟩
  refine ⟨t,D.at_joint.mpr ⟨(D.near i t).mp u,?_⟩,m⟩
  obtain ⟨x,y,n,l,r⟩ := h
  rw [← D.area_card]
  exact one_lt_card.mpr ⟨x,D.at_area.mpr ((D.near x t).mp (D.atPort.mp l).1),
    y,D.at_area.mpr ((D.near y t).mp (D.atPort.mp r).1),n⟩

theorem tight_contacts [Nonempty D.Area] (s : D.Separated) (l : Lower (OrderStates D.le) k)
    (h : 4 < Fintype.card D.Gate) (x : (D.starts true).card=k) (y : (D.starts false).card=k)
    {i : D.Area} (m : i ∈ D.hubs) (c : Bool) :
    ∃ v ∈ D.ports c i, ∃ j, j ∉ D.hubs ∧ v ∈ D.ports c j := by
  let U (b : Bool) := ∃ v ∈ D.ports b i, Shares (D.ports b) v
  let V (b : Bool) := ∃ v ∈ D.ports b i, ∃ j, j ∉ D.hubs ∧ v ∈ D.ports b j
  have w (b) (e : V b) : U b := by
    obtain ⟨v,a,j,n,g⟩ := e
    exact ⟨v,a,i,j,fun t => n (t ▸ m),a,g⟩
  have a : U false → V true := (D.panel s true).needs_neighbour l x m
  have b : U true → V false := (D.panel s false).needs_neighbour (lower_dual l) y m
  have p : V true := (D.shared_port h m).elim (fun u => a (w _ (b u))) a
  cases c
  · exact b (w _ p)
  · exact p

theorem hub_degree [Nonempty D.Area] (s : D.Separated) (l : Lower (OrderStates D.le) k)
    (h : 4 < Fintype.card D.Gate) (x : (D.starts true).card=k) (y : (D.starts false).card=k)
    {i : D.Area} (m : i ∈ D.hubs) : 2 ≤ (D.joint i).card := by
  have pair (c) : ∃ t ∈ D.joint i, t.val ∈ D.starts c := by
    obtain ⟨v,a,j,n,g⟩ := D.tight_contacts s l h x y m c
    exact D.shares_joint v a ⟨i,j,fun t => n (t ▸ m),a,g⟩
  obtain ⟨t,b,r⟩ := pair true
  obtain ⟨u,e,f⟩ := pair false
  exact one_lt_card.mpr ⟨t,b,u,e,fun g => D.not_both s r (g.symm ▸ f)⟩

theorem joint_exists (c : 1 < Fintype.card D.Area) (i : D.Area) : (D.joint i).Nonempty := by
  obtain ⟨j,_,e⟩ := exists_mem_ne (show 1 < (univ : Finset D.Area).card by
    rw [card_univ];exact c) i
  by_contra n
  let Z : D.Area ⊕ D.Gate → Prop := Sum.elim (fun x => x=i) (fun t => t ∈ D.split.neighbors i)
  have step (p) (m : p ∈ D.split.incidences) :
      Z ((Partition.bip D.Area D.Gate).left p) ↔ Z ((Partition.bip D.Area D.Gate).right p) := by
    have t := (D.split.at_i ..).mpr ((D.split.inc _).mp m)
    change p.1=i ↔ p.2 ∈ D.split.neighbors i
    refine ⟨fun g => g ▸ t,fun g => by_contra fun k => n ⟨p.2,D.at_joint.mpr ⟨g,?_⟩⟩⟩
    rw [← D.area_card]
    exact one_lt_card.mpr ⟨p.1,D.at_area.mpr t,i,D.at_area.mpr g,k⟩
  exact e (D.split.connected.conn Z step (.inl i) (mem_univ _) rfl (.inl j) (mem_univ _))

end Honey.World
end Hex
