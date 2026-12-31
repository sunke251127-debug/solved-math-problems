import TrellisTrace

/-! A certificate on the 32 rows. Two strictly positive complementary differences identify the three widths by the area identity. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

def Pattern (x : Frame) (i : Fin 5) : Prop :=
  match i.val with
  | 0 => ∀ s ∈ x.2, s.length=2
  | 1 => x=sheet 20 ∨ x=sheet 27
  | 2 => x=sheet 28
  | 3 => x=sheet 32
  | _ => x=sheet 13 ∨ x=sheet 29

instance (x : Frame) (i : Fin 5) : Decidable (Pattern x i) := by
  unfold Pattern
  split <;> infer_instance

def score (u : Capsule) (x : ℕ) := u.2.2.count (x+2)-u.2.2.count (84-x+2)

set_option maxRecDepth 26000
set_option maxHeartbeats 46000000

theorem complete : ∀ u ∈ album, ∃ i : Fin 5, Pattern u.1 i := by decide +kernel

theorem tests : ∀ u ∈ album,
    (Pattern u.1 1 → 0<score u 40 ∧ 0<score u 49) ∧
    (Pattern u.1 2 → 0<score u 27 ∧ 0<score u 62) ∧
    (Pattern u.1 3 → 0<score u 70 ∧ 0<score u 49) ∧
    (Pattern u.1 4 → 0<score u 57 ∧ 0<score u 49) := by decide +kernel

theorem decode {u : Capsule} (v : u ∈ album) (h : Exhibits D.A u.1)
    (p : Pattern u.1 i) : Profile D i := by
  have a := h.1
  have f (m) : (read D.A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally v h m)
  have r {x : ℕ} (b : 0<x ∧ x<84) (s : 0<score u x) : 0<excess D.A x := by
    rw [Shores.Delta.excess,area a,if_pos b,f,f]
    exact s
  obtain ⟨w,x,y,z⟩ := tests u v
  rcases (show ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i with rfl|rfl|rfl|rfl|rfl
  · apply plain a
    apply eq_empty_iff_forall_notMem.mpr
    intro t e
    have g := all_binary (x:=u.1) a (h.2.2 D rfl) p t
    rw [D.area_card,(D.at_fork 3).mp e] at g
    contradiction
  · exact observed (z:=79) a (r (x:=40) (by decide) (w p).1) (r (x:=49) (by decide) (w p).2)
      (by decide) (by decide) (by decide) rfl
  · exact observed (z:=79) a (r (x:=27) (by decide) (x p).1) (r (x:=62) (by decide) (x p).2)
      (by decide) (by decide) (by decide) rfl
  · exact observed (z:=49) a (r (x:=70) (by decide) (y p).1) (r (x:=49) (by decide) (y p).2)
      (by decide) (by decide) (by decide) rfl
  · exact observed (z:=62) a (r (x:=57) (by decide) (z p).1) (r (x:=49) (by decide) (z p).2)
      (by decide) (by decide) (by decide) rfl

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
