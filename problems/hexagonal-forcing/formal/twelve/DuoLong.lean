import DuoTurn
import DuoHub
import NonaCrown

/-! A 55-cell arm is a four-terminal hub with two binary
attachments, each of which leads to a six-terminal leaf. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {i j r h : D.Area} {t u v : D.Gate} {k : ℕ}

namespace NineArm
variable {D} (x y : D.NineArm t i)

noncomputable def forkBody := x.body ∪ y.tail

theorem fork_size (hk : 3≤k) (a : Optimal D.A k) (n : x.post≠y.post) :
    x.forkBody y ⊆ D.A ∧ (x.forkBody y).card=55 := by
  obtain ⟨u,w⟩ := x.short hk a
  obtain ⟨s,f⟩ := D.wing_size (D.trim_optimal hk a y.post) y.edge.count
    y.edge.near y.edge.parent
  have d : Disjoint x.body y.tail := disjoint_union_left.mpr ⟨
    Disjoint.mono_left (show D.branchBody i t ⊆ D.clip i from sdiff_subset)
      (D.wing_disjoint y.edge.sep y.edge.near y.edge.parent),
    (D.wings_apart i x.edge.own y.edge.own n).disj⟩
  refine ⟨union_subset u s,?_⟩
  rw [forkBody,card_union_of_disjoint d,w,tail,f,(D.six_optimal hk a y.leaf).2.2.2,formula]
  decide

theorem fork_comm : x.forkBody y=y.forkBody x := by
  rw [forkBody,forkBody,body,body,union_right_comm]

theorem fork_at {S : Stock} (menu : ForkMenu S) (hk : 3≤k) (a : Optimal D.A k)
    (n : x.post≠y.post) {c : Bool} (F : Chart c)
    (e : D.clip i=hubCells.toFinset.image F.f)
    (p : D.ThreeDisplays i t x.post y.post F)
    (G : Chart (D.hue t.val)) (o : D.Dock i t G) :
    ∃ X ∈ S, x.forkBody y=X.toFinset.image G.f := by
  obtain ⟨L,R,l,r,g⟩ := menu.checked
  obtain ⟨b,d,f⟩ := p
  obtain ⟨B,m,h⟩ := D.read_panel (D.trim_optimal hk a x.post) x.edge e d
    (six_leaf D hk a x.edge.own x.leaf.1) add6_checked l
  obtain ⟨C,u,w⟩ := D.read_panel (D.trim_optimal hk a y.post) y.edge e f
    (six_leaf D hk a y.edge.own y.leaf.1) add6_checked r
  have q : Apart B.cells.toFinset C.cells.toFinset := by
    apply Apart.back F
    rw [← h,← w]
    exact D.wings_apart i x.edge.own y.edge.own n
  have v := (g _ m _ u q).map F
  rw [List.toFinset_append,List.toFinset_append,image_union,image_union,← e,← h,← w,← b.2] at v
  have j := D.optimal_compact hk a i
  have z := (D.sector i).unique_touch j ((D.sector i).tag_eq.mpr ⟨o.pos,o.tag⟩) b.1
  obtain ⟨N,j',t'⟩ := v _ G z (o.two_cells j)
  have d₁ : Disjoint x.tail ((D.sector i).sight t) :=
    Disjoint.mono_right (D.sight_in_clip x.inside)
      (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent).symm
  have d₂ : Disjoint y.tail ((D.sector i).sight t) :=
    Disjoint.mono_right (D.sight_in_clip y.inside)
      (D.wing_disjoint y.edge.sep y.edge.near y.edge.parent).symm
  refine ⟨N,j',?_⟩
  rw [← t']
  change D.clip i \ (D.sector i).sight t ∪ x.tail ∪ y.tail =
    (D.clip i ∪ x.tail ∪ y.tail) \ (D.sector i).sight t
  conv_rhs => rw [union_sdiff_distrib,union_sdiff_distrib,
    sdiff_eq_self_of_disjoint d₁,sdiff_eq_self_of_disjoint d₂]

theorem fork_list {S : Stock} (menu : ForkMenu S) (hk : 3≤k) (a : Optimal D.A k)
    (n : x.post≠y.post) (G : Chart (D.hue t.val)) (o : D.Dock i t G) :
    ∃ X ∈ S, x.forkBody y=X.toFinset.image G.f := by
  obtain ⟨c,F,e,p⟩ := D.three_form hk a x.small x.inside x.edge.parent
    y.edge.parent n x.color y.color
  rcases p with p|p
  · exact x.fork_at y menu hk a n F e p G o
  rw [x.fork_comm]
  exact y.fork_at x menu hk a n.symm F e p G o

theorem fork_across (n : i≠r) (m : t ∈ D.split.neighbors r) :
    Apart (D.crownAt r t \ (D.sector i).sight t) (x.forkBody y) :=
  (x.across n m).add (((y.off_parent n m).add y.off_room).symm.sub sdiff_subset)

end NineArm
end Hex.Honey.World
