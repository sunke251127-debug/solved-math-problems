import RootProfile

/-! Orient the area tree from a zero incidence to its weight-one partner. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

noncomputable def otherArea (i : D.Area) (t : D.Gate) : D.Area :=
  if h : t ∈ D.joint i then (D.pair_regions h).choose else i

theorem other_joint (a : t ∈ D.joint i) :
    D.otherArea i t ≠ i ∧ t ∈ D.joint (D.otherArea i t) := by
  rw [otherArea,dif_pos a]
  exact (D.pair_regions a).choose_spec

theorem other_unique (b : D.Binary) (a : t ∈ D.joint i)
    (e : t ∈ D.joint j) (q : j ≠ i) : D.otherArea i t=j := by
  obtain ⟨p,m⟩ := D.other_joint a
  have u := D.at_area.mpr (D.at_joint.mp m).1
  rw [D.neighbours_of b a e q.symm,mem_insert,mem_singleton] at u
  exact u.resolve_left p

theorem other_inj (i : D.Area) : Set.InjOn (D.otherArea i) ↑(D.joint i) := by
  intro t a u b e
  obtain ⟨p,m⟩ := D.other_joint (show t ∈ D.joint i from a)
  have s := (D.other_joint (show u ∈ D.joint i from b)).2
  rw [← e] at s
  exact D.shared_gate p.symm (D.at_joint.mp b).1 (D.at_joint.mp s).1
    (D.at_joint.mp a).1 (D.at_joint.mp m).1

noncomputable def downstream (i : D.Area) :=
  (D.zeroPorts i).image (D.otherArea i)

noncomputable def upstream (i : D.Area) :=
  (D.joint i \ D.zeroPorts i).image (D.otherArea i)

theorem zeroPorts_sub_joint (i : D.Area) : D.zeroPorts i ⊆ D.joint i :=
  filter_subset _ _

theorem downstream_card (i : D.Area) :
    (D.downstream i).card=(D.zeroPorts i).card :=
  card_image_of_injOn ((D.other_inj i).mono (D.zeroPorts_sub_joint i))

theorem joint_degree (i : D.Area) :
    (D.upstream i).card+(D.downstream i).card=(D.joint i).card ∧
    (D.joint i).card≤(D.figures i).q := by
  refine ⟨?_,card_le_card (show D.joint i ⊆ D.split.neighbors i from filter_subset _ _)⟩
  rw [D.downstream_card,upstream,card_image_of_injOn
    ((D.other_inj i).mono (show D.joint i \ D.zeroPorts i ⊆ D.joint i from sdiff_subset))]
  exact card_sdiff_add_card_eq_card (D.zeroPorts_sub_joint i)

theorem at_downstream (b : D.Binary) :
    j ∈ D.downstream i ↔ j ≠ i ∧ ∃ t ∈ D.joint i, t ∈ D.joint j ∧ D.valence i t=0 := by
  constructor
  · intro h
    obtain ⟨t,m,rfl⟩ := mem_image.mp h
    obtain ⟨a,q⟩ := mem_filter.mp m
    exact ⟨(D.other_joint a).1,t,a,(D.other_joint a).2,q⟩
  rintro ⟨q,t,m,l,a⟩
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨m,a⟩,D.other_unique b m l q⟩

theorem at_upstream (b : D.Binary) :
    j ∈ D.upstream i ↔ j ≠ i ∧ ∃ t ∈ D.joint i, t ∈ D.joint j ∧ D.valence i t≠0 := by
  constructor
  · intro h
    obtain ⟨t,m,rfl⟩ := mem_image.mp h
    obtain ⟨a,q⟩ := mem_sdiff.mp m
    exact ⟨(D.other_joint a).1,t,a,(D.other_joint a).2,fun e => q (mem_filter.mpr ⟨a,e⟩)⟩
  rintro ⟨q,t,m,l,a⟩
  exact mem_image.mpr ⟨t,mem_sdiff.mpr ⟨m,fun h => a (mem_filter.mp h).2⟩,D.other_unique b m l q⟩

end Hex.Honey.World
