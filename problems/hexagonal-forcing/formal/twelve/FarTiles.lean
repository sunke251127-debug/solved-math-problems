import PathFringe12

/-! Each two-area branch is placed in an oriented body list before the shared four-cell room is restored. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace FarLeg
variable {D} (x : D.FarLeg j t) {B C S : Stock}
    {A : List Pt} {c : Bool} {F : Chart c} {u p : Seat}

theorem by_fringe (hk : 3≤k) (a : Optimal D.A k) (r : D.BranchList x.tip x.post B)
    (s : TailList B C) (z : D.clip x.hub=A.toFinset.image F.f)
    (m : D.Display x.hub t F u) (n : D.Display x.hub x.post F p)
    (w : PathFringe A u p S C) : x.Represents S := by
  have h := D.trim_optimal hk a x.post
  obtain ⟨L,b,y⟩ := D.wing_in_frame h x.edge n r s
  have q : Apart (A.toFinset \ (Seat.cap p).toFinset) (turned p L).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← z,← n.2,← y]
    exact D.wing_far x.edge.sep x.edge.near x.edge.parent
  have valid := (w _ b q).map F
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


theorem hub_body (a : Optimal D.A 12) (z : x.PriceCase true)
    (w : ∀ p : Seat, p=postB ∨ p=postC → PathFringe hubCells postA p S addP8) :
    x.Represents S := by
  obtain ⟨b,o,g,q,d⟩ := z
  have r := D.eight_leaf (by decide) a g q d
    (show x.post ∈ D.joint x.tip by simp [x.edge.own])
  obtain ⟨p,c,F,l,f,m,n⟩ := D.hub_form (by decide) a b x.inside x.edge.parent o
  exact x.by_fringe (by decide) a r addP8_checked f m n (w p l)

end FarLeg

end Hex.Honey.World
