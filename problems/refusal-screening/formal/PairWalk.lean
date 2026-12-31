import PairGround

/-! Linear stability via finite neighbourhoods, without random processes. -/
namespace Screening.Pairs
open Finset
variable {α : Type} [LinearOrder α]
variable {k n j : ℕ} {F : Fam α} {C : Finset α → Finset α}
variable {e g T : Finset α} {x : α}

theorem unionBound {β γ : Type} [DecidableEq γ] (I : Finset β)
    (f : β → Finset γ) (b : ℕ) (h : ∀ i ∈ I, (f i).card ≤ b) :
    (I.biUnion f).card ≤ I.card*b := by
  have t := card_biUnion_le.trans (sum_le_sum h)
  simpa using t

def near (e g : Finset α) : Prop :=
  ∃ y ∈ e, ∃ x, x ∉ e ∧ rep e y x = g

theorem near.sym (h : near e g) : near g e := by
  obtain ⟨y,ym,x,xn,rfl⟩ := h
  have xy : x ≠ y := by rintro rfl;contradiction
  refine ⟨x,mem_insert_self ..,y,by simp [rep,Ne.symm xy],?_⟩
  unfold rep
  rw [erase_insert (by simp [xn]),insert_erase ym]

noncomputable def neigh (F : Fam α) (e : Finset α) : Fam α := by
  classical exact F.filter (near e)

theorem neigh_mem : g ∈ neigh F e ↔ g ∈ F ∧ near e g := by
  classical simp [neigh]

theorem Sys.neighSize (s : Sys F C k n) (em : e ∈ F) :
    (neigh F e).card ≤ k*n := by
  let W (y : α) := (C e).image (fun x => rep e y x)
  have sub : neigh F e ⊆ e.biUnion W := by
    intro g gm
    obtain ⟨gf,y,ym,x,xn,rfl⟩ := neigh_mem.mp gm
    have ne : e ≠ rep e y x := fun eq => xn (by rw [eq];exact mem_insert_self ..)
    obtain ⟨z,zm,zc⟩ := s.meet _ em _ gf ne
    rcases mem_insert.mp zm with rfl|a
    · exact mem_biUnion.mpr ⟨y,ym,mem_image.mpr ⟨_,zc,rfl⟩⟩
    · exact (disjoint_left.mp (s.sep _ em) (mem_erase.mp a).2 zc).elim
  rw [← s.size e em]
  apply (card_le_card sub).trans
  exact unionBound e W n fun _ _ => card_image_le.trans
    ((card_le_card subset_union_right).trans (s.width _ em))

def gap (F : Fam α) (C : Finset α → Finset α) (k j : ℕ) (e : Finset α) : Fam α :=
  ((e ∪ C e).powersetCard k).filter fun T => T ∉ F ∧ (T \ e).card ≤ j

def hitSets (C : Finset α → Finset α) (e : Finset α) (j : ℕ) (x : α) :=
  e.powerset.biUnion fun B => (range (j+1)).biUnion fun i =>
    ((e ∪ C e).powersetCard i).image (fun Y => insert x (Y ∪ B))

theorem Sys.hitSize (s : Sys F C k n) (em : e ∈ F) (j : ℕ) (x : α) (hn : 0 < n) :
    (hitSets C e j x).card ≤ 2^k*((j+1)*n^j) := by
  unfold hitSets
  rw [← s.size e em, ← card_powerset]
  apply unionBound
  intro B _
  conv_rhs => rw [←card_range (j+1)]
  apply unionBound
  intro i im
  apply card_image_le.trans
  rw [card_powersetCard]
  exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (s.width e em) _).trans
    (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp im))))

theorem hitSets_mem (ts : T ⊆ e ∪ C e) (xm : x ∈ T) (xn : x ∉ e)
    (ht : (T \ e).card ≤ j+1) :
    T ∈ hitSets C e j x := by
  let Y := (T \ e).erase x
  have yj : Y.card ≤ j := by
    unfold Y
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨xm,xn⟩)]
    omega
  have ys : Y ⊆ e ∪ C e := fun _ y =>
    ts (mem_sdiff.mp (mem_erase.mp y).2).1
  refine mem_biUnion.mpr ⟨T ∩ e,mem_powerset.mpr inter_subset_right,
    mem_biUnion.mpr ⟨Y.card,mem_range.mpr (by omega),mem_image.mpr
      ⟨Y,mem_powersetCard.mpr ⟨ys,rfl⟩,?_⟩⟩⟩
  ext z
  constructor
  · intro m
    rcases mem_insert.mp m with h|r
    · exact h.symm ▸ xm
    rcases mem_union.mp r with u|v
    · exact (mem_sdiff.mp (mem_erase.mp u).2).1
    · exact (mem_inter.mp v).1
  · intro zm
    by_cases a : z = x
    · exact mem_insert.mpr (Or.inl a)
    apply mem_insert_of_mem
    by_cases b : z ∈ e
    · exact mem_union_right _ (mem_inter.mpr ⟨zm,b⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨a,mem_sdiff.mpr ⟨zm,b⟩⟩)

end Screening.Pairs
