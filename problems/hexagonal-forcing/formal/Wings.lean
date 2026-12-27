import Detach

/-! Recovering a whole system by adding one or two leaves. A wing
contains all cells contributed beyond the parent's clip. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

variable {l : D.Area} {u : D.Gate} {p : Pt} {v : V}

noncomputable def wing (j i : D.Area) (t : D.Gate) :=
  D.branchBody i t ∪ (D.room t.val \ (D.sector j).sight t)

theorem sight_in_clip (a : t ∈ D.split.neighbors i) :
    (D.sector i).sight t ⊆ D.clip i :=
  fun _ h => mem_union_right _ ((D.sector i).in_visible.mpr ⟨_,a,h⟩)

theorem body_cap (a : t ∈ D.split.neighbors i) :
    D.branchBody i t ∪ (D.sector i).sight t=D.clip i :=
  sdiff_union_of_subset (D.sight_in_clip a)

theorem body_count (h : (D.sector i).Compact) (a : t ∈ D.split.neighbors i) :
    (D.branchBody i t).card=(D.clip i).card-2 := by
  rw [branchBody,card_sdiff_of_subset (D.sight_in_clip a),
    ((D.sector i).sight_pair h a).2]

theorem wing_far (n : i ≠ j) (a : t ∈ D.split.neighbors i)
    (b : t ∈ D.split.neighbors j) : Apart (D.branchBody j t) (D.wing j i t) :=
  (D.body_separated n.symm b a).add D.body_back

theorem wing_disjoint (n : i ≠ j) (a : t ∈ D.split.neighbors i)
    (b : t ∈ D.split.neighbors j) : Disjoint (D.clip j) (D.wing j i t) := by
  rw [← D.body_cap b,disjoint_union_left]
  refine ⟨(D.wing_far n a b).disj,disjoint_left.mpr ?_⟩
  intro x g u
  rcases mem_union.mp u with y|y
  · exact D.body_off y (mem_filter.mp g).1
  exact (mem_sdiff.mp y).2 g

theorem wing_label (a : t ∈ D.split.neighbors i)
    (m : p ∈ D.wing j i t) (r : v ∈ corners p) : D.lab v ∈ D.sites i := by
  rcases mem_union.mp m with x|x
  · exact D.body_label x r
  rw [D.room_label (t:=t) (mem_sdiff.mp x).1 r]
  exact (D.near ..).mpr a

theorem leaf_site {b : D.Block} (n : i ≠ l) (w : D.joint i={t})
    (m : b ∈ D.sites i) (r : b ∈ D.sites l) : b=t.val := by
  have z : ¬ D.Alone i b := fun v => n (v _ r).symm
  have x : b ∈ D.tops := by
    by_contra e
    exact z (D.middle_unique (D.atMiddle.mpr ⟨m,e⟩))
  have f : (⟨b,x⟩ : D.Gate) ∈ D.joint i := (D.near_shared m).mpr z
  rw [w] at f
  exact congrArg Subtype.val (mem_singleton.mp f)

theorem wings_apart (j : D.Area) (w : D.joint i={t}) (r : D.joint l={u}) (k : t ≠ u) :
    Apart (D.wing j i t) (D.wing j l u) := by
  have n : i ≠ l := by
    rintro rfl
    exact k (singleton_inj.mp (w.symm.trans r))
  intro p m q z e
  obtain ⟨v,y,d⟩ := overlap_corner e
  have x := D.wing_label (D.at_joint.mp (show t ∈ D.joint i by simp [w])).1 m y
  have a := D.wing_label (D.at_joint.mp (show u ∈ D.joint l by simp [r])).1 z d
  exact k (Subtype.ext ((D.leaf_site n w x a).symm.trans (D.leaf_site n.symm r a x)))

theorem wing_size (h : D.Trim t) (s : D.numRegion t=2)
    (a : t ∈ D.split.neighbors i) (b : t ∈ D.split.neighbors j) :
    D.wing j i t ⊆ D.A ∧ (D.wing j i t).card=(D.clip i).card := by
  refine ⟨union_subset (sdiff_subset.trans (D.clip_card (h.small i)).1)
    (sdiff_subset.trans (D.room_sub _)),?_⟩
  have d : Disjoint (D.branchBody i t) (D.room t.val \ (D.sector j).sight t) :=
    disjoint_left.mpr fun _ x y => D.body_off x (mem_sdiff.mp y).1
  have g : (D.sector j).sight t ⊆ D.room t.val := filter_subset ..
  have f := card_le_card (D.sight_in_clip a)
  rw [((D.sector i).sight_pair (h.small i) a).2] at f
  rw [wing,card_union_of_disjoint d,D.body_count (h.small i) a,card_sdiff_of_subset g,
    ((D.sector j).sight_pair (h.small j) b).2,h.size,s]
  omega
end Hex.Honey.World