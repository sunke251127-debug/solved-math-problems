import StateWindow

/-! A subpatch with surjective state restriction cannot lose any of its nonterminal cells to a terminal of the extension. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

variable {E : World} {v : V} {x : Pt}
variable {D}
theorem window_end (z : StateWindow D.patch E.patch) (h : v ∈ D.U)
    (b : E.Ends (E.lab v)) : D.Ends (D.lab v) := by
  rcases b with b|b
  · left
    intro i m
    have q := (window_order z (D.rep_active i) h).mp (by rwa [D.rep_lab])
    exact (D.rep_lab i).symm.trans (window_block z (D.rep_active i) h (b _ q))
  right
  intro i m
  have q := (window_order z h (D.rep_active i)).mp (by rwa [D.rep_lab])
  exact (D.rep_lab i).symm.trans (window_block z (D.rep_active i) h (b _ q))

theorem window_rest (z : StateWindow D.patch E.patch) : D.rest ⊆ E.rest := by
  intro x i
  have s := D.rest_sub i
  refine mem_sdiff.mpr ⟨window_sub z s,?_⟩
  intro m
  obtain ⟨u,p⟩ := E.terminals.at_all.mp m
  have y := (E.inRoom.mp (show x ∈ E.room u.val from p)).2
  have w {a} (r : a ∈ corners x) : a ∈ D.U := mem_verts.mpr ⟨x,s,r⟩
  have l : Honey.corner x 0 ∈ corners x := mem_corners.mpr ⟨0,rfl⟩
  have f {a} (r : a ∈ corners x) : E.lab a=u.val := (E.labelled.mp (y r)).2
  have e := window_end z (w l) (by rw [f l];exact E.gate u)
  let t : D.Gate := ⟨_,D.inTops.mpr e⟩
  apply (mem_sdiff.mp i).2
  apply D.terminals.at_all.mpr
  refine ⟨t,D.inRoom.mpr ⟨s,?_⟩⟩
  intro a r
  exact D.labelled.mpr ⟨w r,window_block z (w r) (w l) ((f r).trans (f l).symm)⟩

theorem window_area (z : StateWindow D.patch E.patch) (i : D.Area) :
    ∃ j : E.Area, i.val ⊆ j.val := by
  obtain ⟨p,m⟩ := (regions D.rest).non i
  obtain ⟨j,u⟩ := zone_here (window_rest z (zone_sub i m))
  refine ⟨j,fun q h => ?_⟩
  apply (regions D.rest).link i (fun y => y ∈ j.val) _ p m u q h
  intro x _ y n d w
  exact extend_zone (D:=E) w (window_rest z (zone_sub i n)) d

end Hex.Honey.World
