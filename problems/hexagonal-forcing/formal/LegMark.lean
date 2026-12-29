import LegCount
import SpurFit

/-! Normalise a hub and its outer end before installing the
connection to the central region. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 480000

namespace Leg
variable {D} {P : D.Area → Prop} {w : ℕ} (x : D.Leg j t d P w) {B C S : Stock}

def Represents (S : Stock) :=
  ∀ F, D.Dock x.hub t F → ∃ X ∈ S, x.body=X.toFinset.image F.f

theorem represents (hk : 3≤k) (a : Optimal D.A k)
    (r : D.BranchList x.tip x.post B) (s : TailList B C)
    (w : ∀ p : Seat, p=postB ∨ p=postC → SpurList S C p) :
    x.Represents S := by
  obtain ⟨p,c,F,l,z,m,n⟩ := D.hub_form hk a x.small x.inside x.edge.parent x.color
  have h := D.trim_optimal hk a x.post
  obtain ⟨L,b,y⟩ := D.wing_in_frame h x.edge n r s
  have q : Apart (hubCells.toFinset \ (Seat.cap p).toFinset) (turned p L).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← z,← n.2,← y]
    exact D.wing_far x.edge.sep x.edge.near x.edge.parent
  have valid := (w p l _ b q).map F
  rw [List.toFinset_append,image_union,← z,← y,← m.2] at valid
  intro G o
  have k := h.small x.hub
  have f := (D.sector x.hub).unique_touch k ((D.sector x.hub).tag_eq.mpr ⟨o.pos,o.tag⟩) m.1
  obtain ⟨N,u,g⟩ := valid _ G f (o.two_cells k)
  refine ⟨N,u,?_⟩
  have clear : Disjoint x.tail ((D.sector x.hub).sight t) :=
    Disjoint.mono_right (D.sight_in_clip x.inside)
      (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent).symm
  rw [← g]
  change D.clip x.hub \ (D.sector x.hub).sight t ∪ x.tail =
    (D.clip x.hub ∪ x.tail) \ (D.sector x.hub).sight t
  conv_rhs => rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint clear]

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

end Leg
end Hex.Honey.World
