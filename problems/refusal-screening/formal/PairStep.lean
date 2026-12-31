import PairWalk
namespace Screening.Pairs
open Finset
variable {α : Type} [LinearOrder α] [Fintype α]
variable {k n j : ℕ} {F : Fam α} {C : Finset α → Finset α}
variable {e g T : Finset α} {x : α}

noncomputable def localD (F : Fam α) (C : Finset α → Finset α) (e : Finset α) :=
  (defects F C).filter fun p => p.1 = e

theorem Sys.advance (s : Sys F C k n) (em : e ∈ F)
    (m : T ∈ gap F C k (j+1) e) :
    (∃ p ∈ localD F C e, T ∈ hitSets C e j p.2.2) ∨
    (∃ g ∈ neigh F e, T ∈ gap F C k j g) := by
  classical
  obtain ⟨tp,tn,tj⟩ := mem_filter.mp m
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp tp
  have ne : e ≠ T := fun eq => tn (eq ▸ em)
  have mc := (s.size e em).trans tc.symm
  obtain ⟨y,ym,yn⟩ := differ mc ne
  obtain ⟨x,xm,xn⟩ := differ mc.symm (Ne.symm ne)
  by_cases q : ∃ z ∈ T, z ∉ e ∧ rep e y z ∉ F
  · obtain ⟨z,zm,zn,nb⟩ := q
    have zc := (mem_union.mp (ts zm)).resolve_left zn
    exact Or.inl ⟨(e,y,z),mem_filter.mpr ⟨mem_defect.mpr ⟨em,ym,zc,nb⟩,rfl⟩,
      hitSets_mem ts zm zn tj⟩
  have works : ∀ z ∈ T, z ∉ e → rep e y z ∈ F :=
    fun z zm zn => Classical.byContradiction fun b => q ⟨z,zm,zn,b⟩
  let g := rep e y x
  have gm : g ∈ F := works _ xm xn
  have keep : ∀ z ∈ T, z ∉ g → z ∉ e := by
    intro z zm nz ze
    exact nz (mem_insert_of_mem (mem_erase.mpr ⟨fun e => yn (e ▸ zm),ze⟩))
  have ng : g ∈ neigh F e := neigh_mem.mpr ⟨gm,y,ym,x,xn,rfl⟩
  refine Or.inr ⟨g,ng,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,tc⟩,tn,?_⟩⟩
  · intro z zm
    by_cases zg : z ∈ g
    · exact mem_union_left _ zg
    have rm := works z zm (keep z zm zg)
    have gr : g ≠ rep e y z := fun eq => zg (by rw [eq];exact mem_insert_self ..)
    obtain ⟨a,am,ac⟩ := s.meet _ gm _ rm gr
    rcases mem_insert.mp am with rfl|ea
    · exact mem_union_right _ ac
    · exact (disjoint_left.mp (s.sep g gm) (mem_insert_of_mem ea) ac).elim
  · have l : T \ g ⊆ (T \ e).erase x := by
      intro z h
      obtain ⟨zt,zn⟩ := mem_sdiff.mp h
      have zx : z ≠ x := fun ee => zn (by rw [ee];exact mem_insert_self ..)
      exact mem_erase.mpr ⟨zx, mem_sdiff.mpr ⟨zt,keep z zt zn⟩⟩
    have d := card_le_card l
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨xm,xn⟩)] at d
    omega

theorem Sys.advanceBound (s : Sys F C k n) (em : e ∈ F) (j : ℕ) (hn : 0 < n) :
    (gap F C k (j+1) e).card ≤
      (localD F C e).card * (2^k*((j+1)*n^j)) +
        ∑ g ∈ neigh F e, (gap F C k j g).card := by
  let L := localD F C e
  let A (p : Triple α) := hitSets C e j p.2.2
  have sub : gap F C k (j+1) e ⊆ L.biUnion A ∪ (neigh F e).biUnion (gap F C k j) := by
    intro T m
    exact mem_union.mpr ((s.advance em m).imp mem_biUnion.mpr mem_biUnion.mpr)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
    (unionBound L A _ (fun p _ => s.hitSize em j p.2.2 hn)) card_biUnion_le))

end Screening.Pairs
