import CliffRead
import CrestTrace

/-! The second 24-cell side inside a 37-cell branch. The seven-cell mark and the private count distinguish rows 12 and 24 from rows 26 and 30. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option synthInstance.maxSize 2048

namespace Grow.Saddle.Gauge.Reef
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}
open Books.Sections

theorem checks (v : Capsule) (e : v ∈ album) :
    (0<v.2.2.count 37 → v.2.2.count 24≤2) ∧
    (17≤v.2.2.count 2 ∨ 0<v.2.2.count 7 → v.2.2.count 37≤1) ∧
    (0<v.2.2.count 37 ∧ 2≤v.2.2.count 24 ∧ 17≤v.2.2.count 2 ↔ v.1=sheet 12) ∧
    (0<v.2.2.count 37 ∧ 2≤v.2.2.count 24 ∧ 0<v.2.2.count 7 ↔ v.1=sheet 24) := by
  revert v
  decide +kernel

theorem identify (o : Optimal A 10) :
    (0<(read A 37).card → (read A 24).card≤2) ∧
    (17≤(read A 2).card ∨ 0<(read A 7).card → (read A 37).card≤1) ∧
    (0<(read A 37).card ∧ 2≤(read A 24).card ∧ 17≤(read A 2).card ↔ OfTree 12 A) ∧
    (0<(read A 37).card ∧ 2≤(read A 24).card ∧ 0<(read A 7).card ↔ OfTree 24 A) := by
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨v,h,g⟩ := exhibit_entry (D:=D) o
  have f (m) : (read A m).card=v.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally h g m)
  have q (j) : v.1=sheet j ↔ Exhibits A (sheet j) :=
    ⟨fun y => y ▸ (show Exhibits A v.1 from g),fun l => unique_frame g l (Congruent.refl _)⟩
  simp only [f,OfTree,← q]
  exact checks v h

end Grow.Saddle.Gauge.Reef
end Hex.Honey
