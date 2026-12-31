import GableBlade
import FarTiles

/-! The port at t may also meet two other regions. Only the post of this arm must be binary. -/
namespace Hex.Honey.World.Spoke
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {D : World} {i : D.Area} {t : D.Gate} {k : ℕ} (x : D.Spoke t i)
    {B C S : Stock} {A : List Pt} {c : Bool} {F : Chart c} {u p : Seat}

theorem by_fringe (hk : 3≤k) (a : Optimal D.A k) (r : D.BranchList x.tip x.post B)
    (s : TailList B C) (z : D.clip i=A.toFinset.image F.f)
    (m : D.Display i t F u) (n : D.Display i x.post F p)
    (w : PathFringe A u p S C) : D.Drawn t i x.body S := by
  have h := D.trim_optimal hk a x.post
  obtain ⟨L,b,y⟩ := D.wing_in_frame h x.edge n r s
  have q : Apart (A.toFinset \ (Seat.cap p).toFinset) (turned p L).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← z,← n.2,← y]
    exact D.wing_far x.edge.sep x.edge.near x.edge.parent
  have valid := (w _ b q).map F
  rw [List.toFinset_append,image_union,← z,← y,← m.2] at valid
  intro G o
  have k := h.small i
  have f := (D.sector i).unique_touch k ((D.sector i).tag_eq.mpr ⟨o.pos,o.tag⟩) m.1
  obtain ⟨N,u,g⟩ := valid _ G f (o.two_cells k)
  refine ⟨N,u,?_⟩
  have clear : Disjoint x.tail ((D.sector i).sight t) :=
    Disjoint.mono_right (D.sight_in_clip x.inside)
      (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent).symm
  rw [← g]
  change D.clip i \ (D.sector i).sight t ∪ x.tail =
    (D.clip i ∪ x.tail) \ (D.sector i).sight t
  conv_rhs => rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint clear]

end Hex.Honey.World.Spoke
