import TrioCuts
import AsterTriple

/-! Three detached branches of lengths 20 or 24 characterize the four three-arm rows. The shorter branch and private or seven-cell ends resolve all four. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 22000000

namespace Books
open World Sections Shores
variable {A : Finset Pt}

def TriCode (a b c d : ℕ) (i : ℕ) : Prop :=
  3≤a+b ∧ (if i=15 then b=0 ∧ 17≤c else if i=17 then 0<b ∧ 17≤c else
           if i=21 then b=0 ∧ 0<d else i=23 ∧ 0<b ∧ 0<d)

instance (a b c d i : ℕ) : Decidable (TriCode a b c d i) := by
  unfold TriCode
  infer_instance

theorem tri_code (u : Capsule) (v : u ∈ album) :
    u.2.2.count 24 + u.2.2.count 20 ≤ 3 ∧
    ∀ i ∈ [15,17,21,23], (TriCode (u.2.2.count 24) (u.2.2.count 20) (u.2.2.count 2)
      (u.2.2.count 7) i ↔ u.1=sheet i) := by
  revert u
  decide +kernel

theorem tri_read (a : Optimal A 10) :
    (read A 24).card+(read A 20).card≤3 ∧
    ∀ i ∈ [15,17,21,23], (TriCode (read A 24).card (read A 20).card
      (read A 2).card (read A 7).card i ↔ Exhibits A (sheet i)) := by
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)
  have q (j) : u.1=sheet j ↔ Exhibits A (sheet j) :=
    ⟨fun y => y ▸ (show Exhibits A u.1 from g),fun l => unique_frame g l (Congruent.refl _)⟩
  simp only [f]
  obtain ⟨x,y⟩ := tri_code u w
  exact ⟨x,fun i e => (y i e).trans (q i)⟩

end Books
end Hex.Honey
