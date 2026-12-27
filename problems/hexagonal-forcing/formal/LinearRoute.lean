import ExtraPath
import Mathlib.Data.List.Chain

/-! A spanning list can be read from either end. A joint with
three incident regions would break this argument. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}
variable {L M : List D.Area} {v w : D.Area}


def nextRegion (i j : D.Area) : Prop := i ≠ j ∧ ∃ t ∈ D.joint i, t ∈ D.joint j

theorem route_chain {b : Bool} (h : D.Route b L) : L.IsChain D.nextRegion := by
  induction L generalizing b with
  | nil => simp
  | cons i L ih =>
    cases L with
    | nil => simp
    | cons j L =>
      obtain ⟨⟨ne,t,x,y,_⟩,m⟩ := h
      exact List.isChain_cons_cons.mpr ⟨⟨ne,t,x,y⟩,ih m⟩

theorem reverse_chain (h : L.IsChain D.nextRegion) : L.reverse.IsChain D.nextRegion := by
  apply List.isChain_reverse.mpr
  apply h.imp
  intro i j m
  obtain ⟨n,t,x,y⟩ := m
  exact ⟨n.symm,t,y,x⟩

theorem three_stops (a : D.Binary) (x : D.nextRegion i j) (y : D.nextRegion j v)
    (g : D.joint j={t}) : i=v := by
  obtain ⟨d,b,c,f⟩ := x
  obtain ⟨s,u,p,q⟩ := y
  rw [g,mem_singleton] at f p
  subst b u
  have w := D.at_area.mpr (D.at_joint.mp q).1
  rw [D.neighbours_of a c (g.symm ▸ mem_singleton_self t) d,mem_insert,mem_singleton] at w
  exact (w.resolve_right s.symm).symm

theorem leaf_last (a : D.Binary) (h : (i::L).IsChain D.nextRegion) (d : (i::L).Nodup)
    (m : v ∈ L) (g : D.joint v={t}) : (i::L).getLast?=some v := by
  induction L generalizing i with
  | nil => simp at m
  | cons j L ih =>
    obtain ⟨x,y⟩ := List.isChain_cons_cons.mp h
    obtain ⟨n,u⟩ := List.nodup_cons.mp d
    rw [List.getLast?_cons_cons]
    rcases List.mem_cons.mp m with rfl|m
    · cases L with
      | nil => rfl
      | cons w L =>
        have e := D.three_stops a x y.rel_head g
        exact (n (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e)))).elim
    exact ih y u m

theorem head_leaf (a : D.Binary) (s : D.BalTree univ) (f : 1<Fintype.card D.Area)
    (h : (i::L).IsChain D.nextRegion) (d : (i::L).Nodup) (m : (i::L).toFinset=univ) :
    ∃ t, D.joint i={t} := by
  have p : 1<(univ : Finset D.Area).card := by rwa [card_univ]
  obtain ⟨j,_,_,t,g⟩ := D.pick_except s p i
  obtain ⟨v,_,b,u,e⟩ := D.pick_except s p j
  rw [D.ties_all] at g e
  have z {w : D.Area} (ne : w ≠ i) : w ∈ L := by
    have o : w ∈ (i::L).toFinset := by rw [m];exact mem_univ _
    exact (List.mem_cons.mp (List.mem_toFinset.mp o)).resolve_left ne
  by_cases l : v=i
  · exact ⟨u,l ▸ e⟩
  by_cases k : j=i
  · exact ⟨t,k ▸ g⟩
  exact (b (Option.some.inj ((D.leaf_last a h d (z l) e).symm.trans
    (D.leaf_last a h d (z k) g)))).elim

theorem head_is_large (s : D.Rooted r) (q : (D.figures r).q=8) (g : D.joint i={t}) : i ∉ D.hubs := by
  intro h
  have ne : i ≠ r := by
    rintro rfl
    have := (D.atHub.mp h).1
    omega
  obtain ⟨u,b,e⟩ := D.standard_pair s.sep (s.hub ne h) (g.symm ▸ mem_singleton_self t : t ∈ D.joint i)
  have m : u ∈ D.joint i := by rw [e];simp
  rw [g,mem_singleton] at m
  exact b (m ▸ rfl)

end Hex.Honey.World
