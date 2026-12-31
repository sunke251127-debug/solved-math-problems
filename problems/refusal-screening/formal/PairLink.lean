import PairLoss

/-! Projected witnesses and the link at a vertex. -/
namespace Screening.Pairs
open Finset Equiv
variable {α : Type} [LinearOrder α] [Fintype α] {F : Fam α} {C : Finset α → Finset α}
variable {k n : ℕ} {e T : Finset α} {v : α}

noncomputable def atPoint (F : Fam α) (C : Finset α → Finset α) (v : α) :=
  (defects F C).filter fun p => v ∈ p.1 ∧ v ≠ p.2.1

noncomputable def blocked (F : Fam α) (C : Finset α → Finset α) (v : α) :=
  (atPoint F C v).image fun p => p.2.2

theorem clean (z : α) (ok : z ∉ blocked F C v)
    {g : Finset α} {y : α} (gm : g ∈ F) (vg : v ∈ g) (yG : y ∈ g) (ne : v ≠ y)
    (zc : z ∈ C g) : rep g y z ∈ F := by
  by_contra b
  exact ok (mem_image.mpr ⟨(g,y,z),mem_filter.mpr
    ⟨mem_defect.mpr ⟨gm,yG,zc,b⟩,vg,ne⟩,rfl⟩)

theorem Sys.reachable (s : Sys F C k n) (em : e ∈ F) (ve : v ∈ e)
    (tc : T.card = k) (tv : v ∈ T) (ts : T ⊆ e ∪ C e)
    (ok : ∀ z ∈ T, z ≠ v → z ∉ blocked F C v) : T ∈ F := by
  classical
  let J := F.filter fun f => v ∈ f ∧ T ⊆ f ∪ C f
  have ej : e ∈ J := mem_filter.mpr ⟨em,ve,ts⟩
  obtain ⟨g,gm,m⟩ := J.exists_max_image (fun f => (f ∩ T).card) ⟨e,ej⟩
  obtain ⟨gf,vg,tg⟩ := mem_filter.mp gm
  by_contra nt
  have ne : g ≠ T := by rintro rfl; contradiction
  have ec := (s.size g gf).trans tc.symm
  obtain ⟨x,xt,xn⟩ := differ ec.symm (Ne.symm ne)
  obtain ⟨y,yg,yn⟩ := differ ec ne
  have vy : v ≠ y := by rintro rfl; contradiction
  have xv : x ≠ v := by rintro rfl; contradiction
  have xc := (mem_union.mp (tg xt)).resolve_left xn
  let h := rep g y x
  have hm : h ∈ F := clean x (ok x xt xv) gf vg yg vy xc
  have ins : ∀ z ∈ g, z ≠ y → z ∈ h := fun _ m t =>
    mem_insert_of_mem (mem_erase.mpr ⟨t,m⟩)
  have hj : h ∈ J := by
    refine mem_filter.mpr ⟨hm,ins v vg vy,?_⟩
    intro z zt
    by_cases zh : z ∈ h
    · exact mem_union_left _ zh
    have zn : z ∉ g := fun zg => zh (ins z zg fun eq => yn (eq ▸ zt))
    have zc := (mem_union.mp (tg zt)).resolve_left zn
    have q := clean z (ok z zt (by rintro rfl; contradiction)) gf vg yg vy zc
    have diff : h ≠ rep g y z := fun eq => zh (by rw [eq]; exact mem_insert_self ..)
    obtain ⟨r,rm,rc⟩ := s.meet _ hm _ q diff
    rcases mem_insert.mp rm with rfl|d
    · exact mem_union_right _ rc
    · exact (disjoint_left.mp (s.sep _ hm) (mem_insert_of_mem d) rc).elim
  have gt : g ∩ T ⊆ h ∩ T := by
    intro z zm
    obtain ⟨zg,zt⟩ := mem_inter.mp zm
    exact mem_inter.mpr ⟨ins z zg (fun eq => yn (eq ▸ zt)),zt⟩
  have eq := eq_of_subset_of_card_le gt (m h hj)
  have hxt : x ∈ h ∩ T := mem_inter.mpr ⟨mem_insert_self ..,xt⟩
  rw [←eq] at hxt
  exact xn (mem_inter.mp hxt).1

def link (F : Fam α) (v : α) := F.filter (fun e => v ∈ e)

theorem Sys.linkCount (s : Sys F C (k+1) n) (em : e ∈ F) (ve : v ∈ e) :
    ((e ∪ C e).card-1-(atPoint F C v).card).choose k ≤ (link F v).card := by
  let W := (e ∪ C e).erase v \ blocked F C v
  have wc : (e ∪ C e).card-1-(atPoint F C v).card ≤ W.card := by
    have l := card_le_card (show (e ∪ C e).erase v ⊆ W ∪ blocked F C v from
      fun z zm => (by
        by_cases d : z ∈ blocked F C v
        · exact mem_union_right _ d
        · exact mem_union_left _ (mem_sdiff.mpr ⟨zm,d⟩)))
    rw [card_erase_of_mem (mem_union_left _ ve)] at l
    have b : (blocked F C v).card ≤ (atPoint F C v).card := card_image_le
    have o := l.trans (card_union_le ..)
    omega
  apply (Nat.choose_le_choose k wc).trans
  rw [←card_powersetCard]
  refine card_le_card_of_injOn (fun G => insert v G) ?_ ?_
  · intro G m
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp m
    have vn : v ∉ G := fun t => notMem_erase _ _ (mem_sdiff.mp (sub t)).1
    refine mem_filter.mpr ⟨s.reachable em ve ?_ (mem_insert_self ..) ?_ ?_, mem_insert_self ..⟩
    · rw [card_insert_of_notMem vn,ct]
    · exact insert_subset (mem_union_left _ ve) (fun _ zm =>
        (mem_erase.mp (mem_sdiff.mp (sub zm)).1).2)
    · intro z zm ne
      exact (mem_sdiff.mp (sub ((mem_insert.mp zm).resolve_left ne))).2
  · intro B bm G gm q
    have aux : ∀ z ∈ W.powersetCard k, (insert v z).erase v = z := by
      intro Z m
      apply erase_insert
      exact fun t => notMem_erase _ _ (mem_sdiff.mp ((mem_powersetCard.mp m).1 t)).1
    exact (aux B bm).symm.trans ((congrArg (fun z : Finset α => z.erase v) q).trans (aux G gm))

theorem shrink (b a k : ℕ) :
    a.choose (k+1) ≤ (a-b).choose (k+1) + b * (a-1).choose k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul]
    by_cases q : b < a
    · have h := Nat.choose_succ_succ (a-(b+1)) k
      rw [show (a-(b+1)).succ = a-b by omega] at h
      rw [Nat.succ_eq_add_one k] at h
      have m := Nat.choose_le_choose k (show a-(b+1) ≤ a-1 by omega)
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : a ≤ b)] at ih
      rw [Nat.sub_eq_zero_of_le (by omega : a ≤ b+1)]
      omega

end Screening.Pairs
