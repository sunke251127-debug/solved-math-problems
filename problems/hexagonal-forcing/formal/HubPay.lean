import BillSet
/-! One pin is enough for the interior of a non-root hourglass together
with all the terminals assigned to it. Opposite-colour terminals may
belong to arbitrary other regions. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

variable {p : D.Area → Bool} {r : D.Area → ℕ}

theorem middle_pin (a : D.Separated) (h : i ∈ D.hubs)
    (m : x ∈ D.billSet p r i) (w : x ∈ D.middles i) :
    (∀ y ∈ D.middles i, D.view (p i) x y) ∧
    (∀ v ∈ D.ports (p i) i, D.layerBit p v ≠ p i) := by
  have g := (D.pin_as (D.layer_mid p w)).mp (D.bill_member m).2
  obtain ⟨z,tip⟩ := D.table_tip a (!(p i)) i
  obtain ⟨q,t,_⟩ := tip h
  have e : z=x := g z (D.layer_mid p q) (D.via_view.mp (t x w))
  refine ⟨fun y v => e ▸ D.via_view.mp (t y v),?_⟩
  intro v u eq
  have a1 := g v eq (D.through a _ h x (.inl w) v u)
  exact (D.atMiddle.mp w).2 (a1 ▸ D.inTops.mpr (D.in_gate (D.atPort.mp u).2))

theorem hub_single (a : D.Separated) (h : i ∈ D.hubs)
    (m : b ∈ D.ports (p i) i) (n : b ∈ D.sites j) (l : r j < r i) :
    (D.billSet p r i).card ≤ 1 := by
  obtain ⟨q,d⟩ := D.atHub.mp h
  have y := ((D.figures i).shape_four q d).2.1
  by_cases mid : ∃ x ∈ D.billSet p r i, x ∈ D.middles i
  · obtain ⟨x,s,w⟩ := mid
    obtain ⟨u,v⟩ := D.middle_pin a h s w
    have sub : D.billSet p r i ⊆ {x} := by
      intro z hz
      rcases D.bill_split hz y with t|t
      · exact mem_singleton.mpr ((D.law_view _).anti
          ((D.middle_pin a h hz t).1 _ w) (u _ t))
      · exact (v _ t.1 t.2.1).elim
    exact (card_le_card sub).trans (card_singleton _).le
  have sub : D.billSet p r i ⊆ (D.ports (p i) i).erase b := by
    intro z hz
    obtain ⟨u,_,e⟩ := (D.bill_split hz y).resolve_left (fun w => mid ⟨z,hz,w⟩)
    exact mem_erase.mpr ⟨fun x => not_lt.mpr (e _ (x.symm ▸ n)) l,u⟩
  have := card_le_card sub
  rw [card_erase_of_mem m,D.two_ports a (p i) h] at this
  exact this

end Hex.Honey.World
