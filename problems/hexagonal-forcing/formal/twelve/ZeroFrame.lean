import SummitSymmetry
import ShoreSpine
import TideStats

/-! Order ten has precisely six zero-defect rows. They are intrinsic and have the smallest possible number of directed incidences. -/
namespace Hex.Honey
open Finset
set_option synthInstance.maxSize 16384
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup Shores


def MinimalTen (A : Finset Pt) := Optimal A 10 ∧ entries A=22

def FirstSix (A : Finset Pt) :=
  (OfTree 1 A ∨ OfTree 2 A ∨ OfTree 3 A) ∨ (OfTree 4 A ∨ OfTree 5 A ∨ OfTree 6 A)

variable {D : World} {x : Frame}

theorem minimal_iff (a : Optimal D.A 10) :
    MinimalTen D.A ↔ (∑ i,(D.figures i).D)=0 := by
  rw [MinimalTen,and_iff_right a,entries_eq (D:=D) (by decide) a]
  omega

theorem minimal_regions (a : Optimal D.A 10) :
    MinimalTen D.A ↔ Fintype.card D.Area=3 := by
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  rw [minimal_iff a,D.count_areas (by decide) l z]
  omega

theorem minimal_length (e : Exhibits A x) : MinimalTen A ↔ x.1.length=3 := by
  obtain ⟨M,h⟩ := e.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr e.1.1,h⟩
  exact (minimal_regions (D:=D) e.1).trans (by rw [length_at (e.2.2 D rfl) e.1])

set_option maxHeartbeats 4000000 in
theorem short_shelf :
    ∀ x ∈ shelf, x.1.length=3 →
      (x=sheet 1 ∨ x=sheet 2 ∨ x=sheet 3) ∨ (x=sheet 4 ∨ x=sheet 5 ∨ x=sheet 6) := by
  decide +kernel

theorem MinimalTen.iff : MinimalTen A ↔ FirstSix A := by
  constructor
  · intro h
    obtain ⟨x,m,_⟩ := Books.partition.mp h.1
    rcases short_shelf x m.2.1 ((minimal_length m).mp h) with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;>
      unfold FirstSix OfTree <;> tauto
  rintro ((h|h|h)|(h|h|h)) <;> exact (minimal_length h).mpr (by decide +kernel)

theorem minimal_stable : Stable MinimalTen := by
  intro X Y g h
  rw [MinimalTen.iff] at h ⊢
  rcases h with (h|h|h)|(h|h|h) <;> have := stable_tree g h <;> unfold FirstSix <;> tauto

end Grow.Saddle.Gauge

end Hex.Honey
