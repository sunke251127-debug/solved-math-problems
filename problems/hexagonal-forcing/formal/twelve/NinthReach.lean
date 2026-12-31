import NinthFive
import NinthSides
import LegMark

/-! The short end has five cells. Keeping the actual width in the
definition of a leg gives the same clearance and area laws for both ends. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace BentNine
variable {D} {m : ℕ} (x : D.BentNine j t m)

noncomputable def path : D.Leg j t 0 (fun i => (D.figures i).q=m) (D.clip x.tip).card :=
  ⟨x.hub,x.tip,x.post,x.link,x.inner,x.small,x.edge,x.leaf,x.away,rfl,x.apart,
    x.diff,x.color,x.ports,x.pair⟩

theorem branch_side {B C E V : Stock} (a : Optimal D.A 9) (z : D.Binary)
    (r : D.BranchList x.tip x.post B) (s : TailList B C)
    (p : ∀ q : Seat, q=postB ∨ q=postC → SpurList E C q) (w : TailList E V) :
    D.FaceSide j t V x.path.cells :=
  ⟨x.path.away z,fun _ _ _ y =>
    x.path.in_frame z (D.trim_optimal (by decide) a t) y
      (x.path.represents (by decide) a r s p) w⟩

theorem leaf_clear (a : D.Binary) (y : D.JoinAt j i u) (ne : u≠t) :
    Apart (D.wing j i u) x.path.cells := by
  have h : i≠x.hub := fun eq =>
    ne (D.shared_gate x.diff (D.at_joint.mp x.inner).1 (D.at_joint.mp x.link).1
      (eq ▸ y.near) y.parent)
  have d : i≠x.tip := by
    intro eqi
    subst i
    have v : u ∈ D.joint x.tip := by simp [y.own]
    have b := D.at_area.mpr y.parent
    have eq := mem_singleton.mp (x.edge.own ▸ v : u ∈ ({x.post} : Finset D.Gate))
    subst u
    rw [D.neighbours_of a v x.edge.joint x.edge.sep,mem_insert,mem_singleton] at b
    exact x.diff (b.resolve_left y.sep.symm).symm
  intro p b q v e
  obtain ⟨w,l,k⟩ := overlap_corner e
  have m := D.wing_label y.near b l
  rcases x.path.labels v k with g|g
  · exact d (((x.path.only_hub a g m).resolve_left h).resolve_left y.sep)
  exact (x.path.only_tip a g m).elim d h

theorem reached {S T : Stock} (a : Optimal D.A 9) (b : D.Binary)
    (y : D.JoinAt j i u) (ne : u≠t)
    (v : D.FaceSide j u S (D.wing j i u)) (w : D.FaceSide j t T x.path.cells)
    (z : (D.clip j).card+(D.clip i).card+(13+(D.clip x.tip).card)=H 9) :
    D.TwoSides j u t S T := by
  have e := x.leaf_clear b y ne
  refine ⟨_,_,?_,v,w,e⟩
  obtain ⟨o,p⟩ := D.wing_size (D.trim_optimal (by decide) a u) y.count y.near y.parent
  obtain ⟨l,n⟩ := x.path.sizes (by decide) a
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact (by decide) a j)).1 o) l)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨x.path.clear b,e.disj⟩),
    card_union_of_disjoint (D.wing_disjoint y.sep y.near y.parent),n,p,z,a.2.2.2]

theorem two_paths {S T : Stock} (y : D.BentNine j u 6)
    (a : Optimal D.A 9) (b : D.Binary) (ne : t≠u) (q : (D.figures j).q=6) (g : m=2)
    (v : D.FaceSide j t S x.path.cells) (w : D.FaceSide j u T y.path.cells) :
    D.TwoSides j t u S T := by
  have e := x.path.separate y.path b ne
  refine ⟨_,_,?_,v,w,e⟩
  obtain ⟨o,p⟩ := x.path.sizes (by decide) a
  obtain ⟨l,n⟩ := y.path.sizes (by decide) a
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact (by decide) a j)).1 o) l)
  have h := D.clip_counts (by decide) a
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.path.clear b,e.disj⟩),
    card_union_of_disjoint (x.path.clear b),n,p,a.2.2.2,(h _).2.2.2 q,
    (h _).1 (x.leaf.trans g),(h _).2.2.2 y.leaf,formula]
  decide

end BentNine

end Hex.Honey.World
