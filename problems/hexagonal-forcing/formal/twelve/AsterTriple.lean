import AsterKind
import ShoreOrders

/-! The only two order-ten rows admitting three disjoint 24-cell sides. The number of private ends distinguishes them. -/
namespace Hex.Honey.Books
open Finset World Sections Shores
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {A : Finset Pt}

theorem triple_test (u : Capsule) (v : u ∈ album) :
    u.2.2.count 24 ≤ 3 ∧
    (3≤u.2.2.count 24 ∧ 17≤u.2.2.count 2 ↔ u.1=sheet 15) ∧
    (3≤u.2.2.count 24 ∧ u.2.2.count 2<17 ↔ u.1=sheet 21) := by
  revert u
  decide +kernel

theorem triple_read (a : Optimal A 10) :
    (read A 24).card ≤ 3 ∧
    (3≤(read A 24).card ∧ 17≤(read A 2).card ↔ Exhibits A (sheet 15)) ∧
    (3≤(read A 24).card ∧ (read A 2).card<17 ↔ Aster.Kind A) := by
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)
  have q (j) : u.1=sheet j ↔ Exhibits A (sheet j) :=
    ⟨fun y => y ▸ (show Exhibits A u.1 from g),fun l => unique_frame g l (Congruent.refl _)⟩
  rw [f,f]
  obtain ⟨x,y,z⟩ := triple_test u w
  exact ⟨x,y.trans (q 15),z.trans (q 21)⟩

end Hex.Honey.Books
