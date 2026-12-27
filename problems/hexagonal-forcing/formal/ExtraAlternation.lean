import RootProfile
import RootChoice

/-! At every eight-end root the weights force alternation. This
criterion holds even before testing secondary optimality. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

structure TwoKinds : Prop where
  binary : D.Binary
  opposite : ∀ {i j t}, t ∈ D.joint i → t ∈ D.joint j → i ≠ j →
    (i ∈ D.hubs ↔ j ∉ D.hubs)

set_option maxHeartbeats 1000000 in
theorem extra_alternation (p : 0<n) (a : Optimal D.A (4*n+4))
    (g : D.gap r=1) (q : (D.figures r).q=8) :
    D.TwoKinds ∧ D.hubs.card=n := by
  obtain ⟨l,_,_,b,_⟩ := D.one_root p a g
  have no : r ∉ D.hubs := fun h => by have := (D.atHub.mp h).1;omega
  have h := (D.root_profile p a g).1
  rw [erase_eq_of_notMem no] at h
  have z := (D.root_choice p a g).eight q
  have hk : 3 ≤ 4*n+4 := by omega
  have low : Lower (OrderStates D.le) (4*n+4) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have c := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have side {i t} (m : t ∈ D.joint i) :
      D.valence i t=if i ∈ D.hubs then 0 else 1 := by
    by_cases y : i=r
    · subst i
      rw [if_neg no]
      have v : D.valence r t ≠ 0 := fun e =>
        notMem_empty t (z ▸ (show t ∈ D.zeroPorts r from mem_filter.mpr ⟨m,e⟩))
      obtain ⟨d,_,f,_⟩ := D.edge_weight hk low c (D.at_area.mpr (D.at_joint.mp m).1)
      have u := l.binary t
      rw [D.area_card] at u
      omega
    split
    · rename_i k
      exact (D.standard_slot l.sep (l.hub y k) m).1
    rename_i k
    exact ((l.six y k).2.2 _).2 _ (D.hue_port l.sep (D.at_area.mpr (D.at_joint.mp m).1))
  refine ⟨⟨l.binary,?_⟩,by omega⟩
  intro i j t m u d
  have y := l.weight t
  rw [D.neighbours_of l.binary m u d,sum_pair d,side m,side u] at y
  split_ifs at y <;> first | omega | tauto

end Hex.Honey.World
