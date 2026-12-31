import ReedPair
import GableLane

/-! Identification by the two reverse sides at the unique six-cell terminal, plus one local mark if required. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option synthInstance.maxSize 2048

namespace Grow.Saddle.Gauge.Gable
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

open Books.Sections

theorem cases10 (v : Capsule) (h : v∈album) (e : ¬∀ s ∈ v.1.2, s.length=2) :
    (v.2.2.count 51+v.2.2.count 42≤2) ∧
    (v.2.2.count 51+v.2.2.count 59≤2) ∧ v.2.2.count 51≤2 ∧
    (0<v.2.2.count 51 ∧ 0<v.2.2.count 42 ∧ 0<v.2.2.count 33 ↔ v.1=sheet 20) ∧
    (0<v.2.2.count 51 ∧ 0<v.2.2.count 42 ∧ 2≤v.2.2.count 24 ↔ v.1=sheet 27) ∧
    (0<v.2.2.count 51 ∧ 0<v.2.2.count 59 ∧ 18≤v.2.2.count 2 ↔ v.1=sheet 13) ∧
    (0<v.2.2.count 51 ∧ 0<v.2.2.count 59 ∧ 2≤v.2.2.count 24 ↔ v.1=sheet 29) ∧
    (2≤v.2.2.count 51 ↔ v.1=sheet 32) := by
  revert v
  decide +kernel

theorem group10 (o : Optimal A 10) (x : HasTriple A) :
    ((read A 51).card+(read A 42).card≤2) ∧
    ((read A 51).card+(read A 59).card≤2) ∧ (read A 51).card≤2 ∧
    (0<(read A 51).card ∧ 0<(read A 42).card ∧ 0<(read A 33).card ↔ OfTree 20 A) ∧
    (0<(read A 51).card ∧ 0<(read A 42).card ∧ 2≤(read A 24).card ↔ OfTree 27 A) ∧
    (0<(read A 51).card ∧ 0<(read A 59).card ∧ 18≤(read A 2).card ↔ OfTree 13 A) ∧
    (0<(read A 51).card ∧ 0<(read A 59).card ∧ 2≤(read A 24).card ↔ OfTree 29 A) ∧
    (2≤(read A 51).card ↔ OfTree 32 A) := by
  obtain ⟨D,rfl,t,n⟩ := x
  obtain ⟨v,h,g⟩ := exhibit_entry (D:=D) o
  have e : ¬∀ s ∈ v.1.2, s.length=2 := by
    intro l
    have r := all_binary (x:=v.1) o (g.2.2 D rfl) l t
    rw [D.area_card,(D.at_fork 3).mp n] at r
    contradiction
  have f (m) : (read D.A m).card=v.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally h g m)
  have q (j) : v.1=sheet j ↔ Exhibits D.A (sheet j) :=
    ⟨fun y => y ▸ (show Exhibits D.A v.1 from g),fun l => unique_frame g l (Congruent.refl _)⟩
  simp only [f,OfTree,← q]
  exact cases10 v h e

end Grow.Saddle.Gauge.Gable
end Hex.Honey
