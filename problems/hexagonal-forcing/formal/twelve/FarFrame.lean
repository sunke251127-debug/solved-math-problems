import FarLeg

/-! Pass from the inner attachment to a placement in the chart of its parent. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace FarLeg
variable {D} (x : D.FarLeg j t) {B S : Stock}

def Represents (S : Stock) :=
  ∀ F, D.Dock x.hub t F → ∃ X ∈ S, x.body=X.toFinset.image F.f

theorem tail_at (a : D.Binary) {F : Chart (D.hue t.val)}
    (h : D.Trim t) (r : D.Dock j t F)
    (b : x.Represents B) (v : TailList B S) :
    ∃ Z ∈ S, x.cells=Z.toFinset.image F.f := by
  obtain ⟨L,g,y,G,u,e⟩ := D.shared_layout h x.pair x.diff x.inside r
  obtain ⟨X,m,o⟩ := b G u
  have z : G.f 0=F.f L.side.1 := by rw [e,Function.comp_apply,Seat.home]
  have w : x.body=(turned L.side X).toFinset.image F.f := by
    rw [o,e,turned,map_list,image_image]
  have test : Apart (x.body \ {G.f 0}) (insert (F.f 0) (D.room t.val)) := by
    intro p l q f
    obtain ⟨i,j'⟩ := mem_sdiff.mp l
    rcases mem_union.mp i with i|i
    · rcases mem_insert.mp f with rfl|f
      · exact D.body_separated x.diff x.inside r.link _ i _ (D.at_origin r)
      exact D.body_free (h.small x.hub) u _ (mem_sdiff.mpr ⟨i,j'⟩) _ f
    rcases mem_insert.mp f with rfl|f
    · exact x.tip_far a _ i _ (mem_union_left _ r.pos)
    exact x.off_room _ i _ f
  have check : addon L X ∈ S := by
    apply v L g X m
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,image_singleton,List.toFinset_cons,image_insert,← w,← z,← y]
    exact test
  refine ⟨_,check,?_⟩
  rw [addon,List.toFinset_append,without_set,image_union,image_sdiff _ _ F.inj,
    ← w,← y,← D.front_pair (h.small j) r]
  exact union_right_comm _ _ _

theorem in_frame (a : D.Binary) {c : Bool} {F : Chart c} {s : Seat}
    (h : D.Trim t) (p : D.Display j t F s)
    (b : x.Represents B) (v : TailList B S) :
    ∃ Z ∈ S, x.cells=(turned s Z).toFinset.image F.f := by
  obtain ⟨G,r,e⟩ := D.show_dock (h.small j) x.parent p
  obtain ⟨Z,u,f⟩ := x.tail_at a h r b v
  exact ⟨Z,u,by rw [f,e,turned,map_list,image_image]⟩


end FarLeg

end Hex.Honey.World
