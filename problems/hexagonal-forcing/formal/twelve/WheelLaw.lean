import WheelWorld
import TreeFixed
import PairParity

/-! Incidence action, edge parity and a unique fixed area for every colour-exchanging involution. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

noncomputable def nodes : D.Area ⊕ D.Gate → D.Area ⊕ D.Gate := Sum.map p.areaMap p.gateMap
noncomputable def edges : D.Area × D.Gate → D.Area × D.Gate := Prod.map p.areaMap p.gateMap

theorem transport : ∀ e ∈ D.split.incidences,
    p.edges e ∈ D.split.incidences ∧ (Partition.bip D.Area D.Gate).left (p.edges e)=p.nodes ((Partition.bip D.Area D.Gate).left e) ∧
      (Partition.bip D.Area D.Gate).right (p.edges e)=p.nodes ((Partition.bip D.Area D.Gate).right e) := by
  rintro ⟨h,t⟩ m
  have w : t ∈ D.split.neighbors h :=
    (D.split.at_i h t).mpr ((D.split.inc (h,t)).mp m)
  constructor
  · change (p.areaMap h,p.gateMap t) ∈ D.split.incidences
    rw [D.split.inc]
    exact (D.split.at_i (p.areaMap h) (p.gateMap t)).mp (p.port w)
  exact ⟨rfl,rfl⟩

theorem edge_count : D.split.incidences.card+1=(univ : Finset (D.Area ⊕ D.Gate)).card := by
  rw [card_univ,Fintype.card_sum]
  exact D.split.fixed_values.1

theorem count_areas (c : (!tint p.g.turn)=true) (hk : 3≤k) (a : Optimal D.A k) :
    Fintype.card D.Area%2=1 := by
  have t := paired_card p.gate_action (X:=univ) (fun _ _ => mem_univ _)
    (fun _ _ => p.free_terminals c hk a _)
  have b : Function.Involutive p.edges := by
    rintro ⟨i,v⟩
    exact Prod.ext (p.area_action i) (p.gate_action v)
  have f := paired_card (X:=D.split.incidences) b (fun _ h => (p.transport _ h).1)
    (fun e _ ne => p.free_terminals c hk a e.2 (congrArg Prod.snd ne))
  have h := D.split.fixed_values.1
  rw [card_univ] at t
  omega

theorem center (c : (!tint p.g.turn)=true) (hk : 3≤k) (a : Optimal D.A k) :
    ∃ i, p.areaMap i=i := by
  by_contra! q
  have t := paired_card p.area_action (X:=univ) (fun _ _ => mem_univ _) (fun i _ => q i)
  rw [card_univ] at t
  have := p.count_areas c hk a
  omega

theorem unique (c : (!tint p.g.turn)=true) (hk : 3≤k) (a : Optimal D.A k)
    (b : p.areaMap i=i) (w : p.areaMap j=j) : j=i := by
  suffices e : (Sum.inl j : D.Area ⊕ D.Gate)=Sum.inl i from Sum.inl.inj e
  exact Net.tree_fixed_unique (f:=p.nodes) (g:=p.edges) D.split.connected.conn (edge_count (D:=D))
    (mem_univ _) (mem_univ _) (congrArg Sum.inl b) (congrArg Sum.inl w)
    p.transport (fun e _ n => p.free_terminals c hk a e.2 (congrArg Prod.snd n))
    (fun _ => mem_univ _)

end Wheel

end Hex.Honey.World
