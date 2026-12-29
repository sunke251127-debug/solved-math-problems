import StripTest
import TrineParity

/-! A connected region that is invariant under a map reversing the first coordinate about 2 must reach column 2. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow
variable {i : D.Area} {t : D.Gate} {u : Pt}

theorem inside_clip (i : D.Area) : D.clip i ⊆ D.A := by
  intro x m
  rcases mem_union.mp m with v|v
  · exact D.area_sub i v
  obtain ⟨t,_,w⟩ := (D.sector i).in_visible.mp v
  exact D.room_sub t.val (mem_filter.mp w).1

theorem inside_shadow (v : D.Shadow3 i t u) : u ∈ D.A := by
  rcases v with w|⟨j,_,_,w⟩
  · exact D.room_sub t.val w
  exact inside_clip j w

theorem axis_touch (f : Flat A) (e : A=A.image g.map) (r : ∀ x, (g.map x).1=4-x.1) :
    ∃ x ∈ A, x.1=2 := by
  by_contra! z
  obtain ⟨x,h⟩ := f.non
  have m : g.map x ∈ A := e.symm ▸ mem_image_of_mem _ h
  have y : x.1<2 ↔ (g.map x).1<2 := by
    apply Iff.of_eq
    exact f.linked.constant (f:=fun v => v.1<2) (fun p u q v d => by
      have := ThreeArms.gap (.inr d)
      have := ThreeArms.gap (.inr d.symm)
      have := z p u
      have := z q v
      apply propext
      omega) h m
  rw [r] at y
  have := z x h
  omega

theorem at_axis (p : D.Wheel) (v : p.areaMap i=i)
    (r : ∀ x, (p.g.map x).1=4-x.1) : ∃ x ∈ i.val, x.1=2 := by
  have y := p.area i
  rw [v,funext p.g.action] at y
  exact axis_touch (D.area_flat i) y r

end Ternary

end Hex.Honey
