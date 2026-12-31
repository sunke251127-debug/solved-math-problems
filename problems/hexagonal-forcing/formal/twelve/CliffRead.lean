import ReedPair

/-! Two detached sides with 20 and 37 cells can occur together in exactly four tree types. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option synthInstance.maxSize 2048

namespace Grow.Saddle.Gauge.Cliff
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

open Books.Sections

theorem tests (v : Capsule) (e : v ∈ album) :
    v.2.2.count 29+v.2.2.count 37≤2 ∧
    (0<v.2.2.count 29 ∧ 0<v.2.2.count 37 ∧ 17≤v.2.2.count 2 ↔ v.1=sheet 11) ∧
    (0<v.2.2.count 29 ∧ 0<v.2.2.count 37 ∧ 0<v.2.2.count 7 ↔ v.1=sheet 25) ∧
    (0<v.2.2.count 29 ∧ 0<v.2.2.count 37 ∧ 2≤v.2.2.count 24 ↔ v.1=sheet 26) ∧
    (0<v.2.2.count 29 ∧ 0<v.2.2.count 37 ∧ 0<v.2.2.count 16 ↔ v.1=sheet 31) ∧
    (0<v.2.2.count 29 ∧ 0<v.2.2.count 37 ↔ v.1=sheet 11 ∨ v.1=sheet 25 ∨ v.1=sheet 26 ∨ v.1=sheet 31) := by
  revert v
  decide +kernel

theorem paired (o : Optimal A 10) :
    (read A 29).card+(read A 37).card≤2 ∧
    (0<(read A 29).card ∧ 0<(read A 37).card ∧ 17≤(read A 2).card ↔ OfTree 11 A) ∧
    (0<(read A 29).card ∧ 0<(read A 37).card ∧ 0<(read A 7).card ↔ OfTree 25 A) ∧
    (0<(read A 29).card ∧ 0<(read A 37).card ∧ 2≤(read A 24).card ↔ OfTree 26 A) ∧
    (0<(read A 29).card ∧ 0<(read A 37).card ∧ 0<(read A 16).card ↔ OfTree 31 A) ∧
    (0<(read A 29).card ∧ 0<(read A 37).card ↔ OfTree 11 A ∨ OfTree 25 A ∨ OfTree 26 A ∨ OfTree 31 A) := by
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨v,h,g⟩ := exhibit_entry (D:=D) o
  have f (m) : (read A m).card=v.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally h g m)
  have q (j) : v.1=sheet j ↔ Exhibits A (sheet j) :=
    ⟨fun y => y ▸ (show Exhibits A v.1 from g),fun l => unique_frame g l (Congruent.refl _)⟩
  simp only [f,OfTree,← q]
  exact tests v h

end Grow.Saddle.Gauge.Cliff
end Hex.Honey
