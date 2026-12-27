import ShortFork
import Store6x34

/-! Both attachments of a two-port middle region are forced
once a coordinate system for the first one is chosen. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000


theorem twin_marks (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures j).q=2)
    (m : t ∈ D.split.neighbors j) (b : u ∈ D.split.neighbors j) (n : t ≠ u) :
    ∃ (c : Bool) (F : Chart c), D.clip j=twinBase.toFinset.image F.f ∧
      D.Display j t F ((0,0),0) ∧ D.Display j u F ((0,0),3) := by
  have h := D.optimal_compact hk a j
  obtain ⟨F,d⟩ := D.dock_exists h m
  obtain ⟨B,x,e⟩ := D.two_leaf hk a q F d
  rw [branch2,List.mem_singleton] at x
  subst B
  have z := D.region_list hk a.2.2.1 a.2.2.2 j
  unfold Region.listed at z
  have f : j.val.card=(D.figures j).x+(D.figures j).y+(D.figures j).z := (D.sector j).area
  have p : j.val={F.f 0} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show F.f 0 ∈ j.val from d.pos))
    (by rw [card_singleton];omega)).symm
  have cap := D.front_pair h d
  refine ⟨_,F,?_,⟨(D.sector j).tag_eq.mpr ⟨d.pos,d.tag⟩,?_⟩,?_,?_⟩
  · rw [← D.body_cap m,e,cap,← image_union]
    exact congrArg (Finset.image F.f) (by decide +kernel)
  · rw [cap]
    exact congrArg (Finset.image F.f) (by decide +kernel)
  · obtain ⟨v,o,w⟩ := (D.sector j).chosen b
    have g : v=F.f 0 := mem_singleton.mp (p ▸ o)
    subst v
    exact (D.sector j).tag_eq.mpr ⟨o,w⟩
  · have u' : (D.sector j).sight u ⊆ D.branchBody j t \ {F.f 0} := by
      intro v l
      have o := (mem_filter.mp l).1
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨D.sight_in_clip b l,fun y =>
        disjoint_left.mp (apart_cells (D.terminals.sep n)) (mem_filter.mp y).1 o⟩,
        fun y => disjoint_left.mp (D.diff j u) (p.symm ▸ y) o⟩
    have y : D.branchBody j t \ {F.f 0}=(Seat.cap ((0,0),3)).toFinset.image F.f := by
      rw [e,← image_singleton,← image_sdiff _ _ F.inj]
      exact congrArg (Finset.image F.f) (by decide +kernel)
    rw [y] at u'
    apply eq_of_subset_of_card_le u'
    rw [card_image_of_injective _ F.inj,((D.sector j).sight_pair h b).2]
    decide +kernel

theorem twin_fork (a : Optimal D.A 6) (x : D.JoinAt j i t) (y : D.JoinAt j r u)
    (ne : t ≠ u) (q : (D.figures j).q=2) (b : (D.figures i).q=6) (d : (D.figures r).q=6) :
    Within Store6x34.family D.A := by
  have hk : 3≤6 := by decide
  obtain ⟨_,F,e,p,w⟩ := D.twin_marks hk a q x.parent y.parent ne
  have g := D.join_whole hk a x y ne (by
    rw [(D.clip_counts hk a j).1 q,(D.clip_counts hk a i).2.2.2 b,
      (D.clip_counts hk a r).2.2.2 d,formula]
    decide)
  exact D.fork_in_frame (D.trim_optimal hk a t) (D.trim_optimal hk a u) x y ne g
    (six_leaf D hk a x.own b) (six_leaf D hk a y.own d) add6_checked add6_checked e p w
    Store6x34.cover

end Hex.Honey.World
