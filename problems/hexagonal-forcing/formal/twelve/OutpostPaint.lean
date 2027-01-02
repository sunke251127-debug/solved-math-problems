import TrineRead

/-! Mark a cell by the projection of every one of its corners. Marks of different terminals are disjoint even at the boundary. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

def Paint (r : D.Area) (t : D.Gate) (x : Pt) :=
  ∀ v ∈ corners x, D.route r (D.lab v)=t.val

def Inked (r : D.Area) (t : D.Gate) (x : Pt) :=
  D.Paint r t x ∧ ∀ y ∈ D.branchBody r t, ¬(x=y ∨ Adj x y)

variable {x y : Pt}

theorem paint_gap (n : t≠u) (a : D.Paint r t x) (b : D.Paint r u y) :
    ¬(x=y ∨ Adj x y) := by
  intro e
  obtain ⟨v,c,d⟩ := overlap_corner e
  exact n (Subtype.ext ((a v c).symm.trans (b v d)))

theorem paint_room (w : t ∈ D.split.neighbors r) (h : x ∈ D.room t.val) :
    D.Paint r t x := by
  intro v m
  rw [D.room_label h m]
  exact D.route_self ((D.near ..).mpr w)

theorem ink_area (n : i≠r) (m : t ∈ D.split.neighbors i)
    (w : t ∈ D.split.neighbors r) (h : x ∈ D.branchBody i t) :
    D.Inked r t x := by
  refine ⟨?_,(D.points_arm n m w h).clear⟩
  intro v b
  have e := (D.retract r (fun z => decide (z=t.val))).2 i n _
    (D.body_label h b) _ ((D.near ..).mpr m)
  simpa [D.route_self ((D.near ..).mpr w)] using e

theorem ink_end {B : List Pt} {F : Chart (D.hue t.val)}
    (g : (D.sector r).Compact) (b : D.Dock r t F)
    (w : D.room t.val=B.toFinset.image F.f)
    (h : x ∈ B.filter (fun p => decide (p ∉ basePair))) :
    D.Inked r t (F.f x) := by
  obtain ⟨f,z⟩ := List.mem_filter.mp h
  have u : F.f x ∈ D.room t.val := w.symm ▸ mem_image_of_mem _ (List.mem_toFinset.mpr f)
  refine ⟨D.paint_room b.link u,(D.points_end b.link (mem_sdiff.mpr ⟨u,?_⟩)).clear⟩
  rw [← b.two_cells g,mem_insert,mem_singleton]
  exact fun v => (of_decide_eq_true z)
    (by simpa [basePair] using v.imp (fun a => F.inj a) (fun a => F.inj a))

end World
end Hex.Honey
