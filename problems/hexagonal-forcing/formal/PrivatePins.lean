import ClipBorder

/-! A necessary local lower bound valid for any number of shared terminals.
Pinning all extremal blocks of one colour except those private to the
chosen region fixes the entire exterior, including the interface. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

variable {v : V} {b : D.Block} {p : Pt} {n : ℕ}

noncomputable def owned (c : Bool) (i : D.Area) := (D.ports c i).filter (D.Alone i)

theorem external_start (r : j ≠ i) (m : b ∈ D.sites j) (c : Bool) :
    ∃ x ∈ D.starts c \ D.owned c i, D.view c x b := by
  have start : ∃ x ∈ D.ports c j, D.view c x b := by
    rcases D.site_split c m with a|a|a
    · exact D.from_start c a
    · exact ⟨_,a,(D.law_view _).refl _⟩
    exact D.local_source _ (.inr a)
  obtain ⟨x,u,h⟩ := start
  obtain ⟨k,w⟩ := D.atPort.mp u
  exact ⟨x,mem_sdiff.mpr ⟨w,fun z => r ((mem_filter.mp z).2 _ k)⟩,h⟩

theorem exterior_mark (w : b ∈ D.starts c \ D.owned c i)
    (m : v ∈ D.U) (g : D.lab v=b) :
    v ∈ outsidePart D.A (D.clip i) (D.interfaceV i) := by
  by_cases y : v ∈ verts (D.clip i)
  · refine mem_union_right _ (mem_filter.mpr ⟨y,fun e => (mem_sdiff.mp w).2 ?_⟩)
    rw [← g] at w ⊢
    exact mem_filter.mpr ⟨D.atPort.mpr ⟨D.clip_label y,(mem_sdiff.mp w).1⟩,e⟩
  exact mem_union_left _ (mem_sdiff.mpr ⟨m,y⟩)

theorem exterior_pins (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (c : Bool) : ∃ S ⊆ colour (outsidePart D.A (D.clip i) (D.interfaceV i)) c,
    S.card + (D.owned c i).card ≤ k ∧
    ∀ Y, Maximum (· ∈ D.A) Y → S ⊆ Y → Solid (outsidePart D.A (D.clip i) (D.interfaceV i)) Y c := by
  let R := D.starts c \ D.owned c i
  choose u m f d using fun b => D.mark b c
  refine ⟨R.image u,?_,?_,?_⟩
  · intro v g
    obtain ⟨b,p,rfl⟩ := mem_image.mp g
    exact in_colour.mpr ⟨D.exterior_mark p (m b) (f b),d b⟩
  · have l : D.owned c i ⊆ D.starts c := (filter_subset ..).trans (D.port_sub ..)
    have r : R.card+(D.owned c i).card=(D.starts c).card := card_sdiff_add_card_eq_card l
    have q := D.actual_tight (show 3 ≤ forcing D.A by rw [a.2.2.1]; exact hk)
      (by rw [a.2.2.1]; exact a.2.2.2)
    rw [a.2.2.1] at q
    apply le_trans (Nat.add_le_add_right card_image_le _)
    rw [r]
    cases c
    · exact q.2.1.le
    exact q.1.le
  intro Y y e v l
  have w : v ∈ D.U := by
    rcases mem_union.mp l with r|r
    · exact (mem_sdiff.mp r).1
    exact verts_mono (D.clip_card h).1 (mem_filter.mp r).1
  obtain ⟨j,t,b⟩ := D.to_other hk a h l
  obtain ⟨x,rx,z⟩ := D.external_start t b c
  obtain ⟨g,r⟩ := D.max_read y
  have o := ((r _ (m x)).mp (e (mem_image_of_mem u rx))).trans (d x)
  rw [f] at o
  have q : (truth Y ∘ D.rep) (D.lab v)=c := by
    cases c
    · exact Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (o.symm.trans (g _ _ z h)))
    exact g _ _ z o
  rw [r v w,q,eq_comm]

theorem private_lower (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (u : Anchored (D.clip i) (D.interfaceV i) c n) : (D.owned c i).card ≤ n := by
  obtain ⟨S,r,m,f⟩ := D.exterior_pins hk a h c
  have := D.lift_anchor (D.clip_card h).1 (filter_subset ..) (fun _ => D.overlap hk a h) u r f
  have := a.2.2.1
  omega

end Hex.Honey.World
