import ZeroCensus
import SummitTotal
import ShoreOrders
import DuoChiral

/-! Recognize a union of eight trees from three scalar readings. Its complement has trivial point group. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup Shores World Books.Sections

def evenList (L : List ℕ) : ℤ :=
  ((List.range 85).map fun m => (L.count m:ℤ)*(if stamp m%2=1 then 0 else 1)).sum

set_option maxRecDepth 12000 in
set_option maxHeartbeats 25000000 in
theorem negative_key : ∀ u ∈ album,
    (20<evenList u.2.2 ↔ u.1=sheet 28) := by decide +kernel

theorem negative_row {D : World} (a : Optimal D.A 10) :
    D.losses.Nonempty ↔ OfTree 28 D.A := by
  obtain ⟨u,h,b⟩ := exhibit_entry a
  have c : D.A.card=84 := a.2.2.2.trans (by rw [formula]; decide)
  have e : Shores.regular D.A=evenList u.2.2 := by
    rw [Shores.regular,meter,c,evenList,← List.sum_toFinset _ (List.nodup_range (n:=85)),
      List.toFinset_range]
    apply sum_congr rfl
    intro m _
    rw [exact_count (D:=D) (by decide : 3≤10) a,entry_tally h b]
  have y := negative_key u h
  rw [← e,regular_eq (D:=D) (by decide : 3≤10) a] at y
  refine Iff.trans (b:=20<2*(10:ℤ)+2*(D.losses.card:ℤ)) ?_ (y.trans ?_)
  · rw [← card_pos]
    omega
  exact ⟨fun w => show Exhibits D.A (sheet 28) from w ▸ (show Exhibits D.A u.1 from b),
    fun g => unique_frame b g (Congruent.refl _)⟩

theorem row28 : NegativeTen A ↔ OfTree 28 A := by
  constructor
  · rintro ⟨a,D,rfl,l⟩
    exact (negative_row a).mp l
  intro h
  obtain ⟨M,b⟩ := h.1.2.1
  exact ⟨h.1,⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩,rfl,(negative_row h.1).mpr h⟩

def EightTrees (A : Finset Pt) := MinimalTen A ∨ OfTree 28 A ∨ OfTree 30 A

theorem eight_test (a : Optimal A 10) :
    EightTrees A ↔ entries A=22 ∨ 20<Shores.regular A ∨ 2≤(read A 37).card := by
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  have r : 20<Shores.regular A ↔ OfTree 28 A := by
    rw [regular_eq (D:=D) (by decide : 3≤10) a,← negative_row (D:=D) a,← card_pos]
    omega
  rw [EightTrees,MinimalTen,and_iff_right a,r,
    (twin_read (.inr ⟨rfl,rfl⟩ : TwinSize 37 30) a).2]
  rfl

theorem eight_stable : Stable EightTrees := by
  intro X Y e h
  rcases h with h|h|h
  · exact .inl (minimal_stable e h)
  · exact .inr (.inl (stable_tree e h))
  exact .inr (.inr (stable_tree e h))

theorem eight_opt (h : EightTrees A) : Optimal A 10 := by
  rcases h with h|h|h <;> exact h.1

theorem outside_plain (a : Optimal A 10) (h : ¬EightTrees A) : Asymmetric A := by
  by_contra y
  apply h
  rcases where_ten a ((symmetry_ten a).mpr y) with (b|b)|b
  · exact .inl ((minimal_length b).mpr (by decide +kernel))
  · exact .inl ((minimal_length b).mpr (by decide +kernel))
  exact .inr (.inr b)

end Grow.Saddle.Gauge

end Hex.Honey
