import SplitFaces

/-! All small minimal transversals of each extremal family. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

theorem minimal_eq (h : MinimalHit H S) (m : Meets H T) (sub : T ⊆ S) : S=T := by
  refine Subset.antisymm ?_ sub
  intro x xs
  by_contra n
  apply h.2 x xs
  intro f fm
  obtain ⟨y,yf,yt⟩ := m _ fm
  exact ⟨y,yf,mem_erase.mpr ⟨fun u => n (u ▸ yt),sub yt⟩⟩

theorem small_list (a : Groups X T P m) (b : Between H X T P)
    (cost : X.card+m=K+2) (mp : 2 ≤ m) (S : Finset α) :
    MinimalHit H S ∧ S.card ≤ K ↔
    S=T ∨ (∃ x ∈ T, S=X.erase x) ∨
      (∃ e ∈ eligible X T, S=proposal X P e) := by
  constructor
  · rintro ⟨h,k⟩
    by_cases sub : T ⊆ S
    · exact Or.inl (minimal_eq h (between_min a b).1 sub)
    obtain ⟨x,xt,no⟩ := Finset.not_subset.mp sub
    by_cases all : X.erase x ⊆ S
    · exact Or.inr (Or.inl ⟨x,xt,minimal_eq h (omit_min a b xt).1 all⟩)
    obtain ⟨y,ym,yn⟩ := Finset.not_subset.mp all
    obtain ⟨n,yx⟩ := mem_erase.mp ym
    have p := eligible_mk a.sub xt yx (Ne.symm n)
    have d : Disjoint ({x,y} : Finset α) S := by
      refine disjoint_left.mpr fun z zm zs => ?_
      simp only [mem_insert,mem_singleton] at zm
      rcases zm with rfl|rfl <;> contradiction
    exact Or.inr (Or.inr ⟨_,p,forced_proposal a cost mp p (h.1.down b.1) d k⟩)
  · have top : X.card ≤ K := by omega
    rintro (rfl|⟨x,p,rfl⟩|⟨e,p,rfl⟩)
    · exact ⟨minimum_minimal (between_min a b),a.few.le.trans top⟩
    · exact ⟨omit_min a b p,(card_le_card (erase_subset _ _)).trans top⟩
    · exact ⟨proposal_min a b cost mp p,(proposed_size a p cost).le⟩

theorem covers_fan [Fintype α] (a : Groups X T P m) (b : Between H X T P)
    (cost : X.card+m=K+2) (mp : 2 ≤ m) : supp (fan X T P) ⊆ unionMin H K := by
  intro x p
  have add (S : Finset α) (u : x ∈ S)
      (v : S=T ∨ (∃ y ∈ T, S=X.erase y) ∨ (∃ e ∈ eligible X T, S=proposal X P e)) :
      x ∈ unionMin H K := by
    obtain ⟨q,w⟩ := (small_list a b cost mp S).mpr v
    exact mem_unionMin.mpr ⟨S,q,w,u⟩
  by_cases tx : x ∈ T
  · exact add _ tx (Or.inl rfl)
  obtain ⟨f,fm,xf⟩ := mem_biUnion.mp p
  obtain ⟨e,ep,z,zp,rfl⟩ := mem_fan.mp fm
  rcases mem_insert.mp xf with rfl|xe
  · exact add _ (mem_union_right (X \ e) zp) (Or.inr (Or.inr ⟨e,ep,rfl⟩))
  · obtain ⟨y,yt⟩ := card_pos.mp a.ht
    have u : x ∈ X.erase y := mem_erase.mpr ⟨fun h => tx (h.symm ▸ yt),(mem_eligible.mp ep).1 xe⟩
    exact add _ u (Or.inr (Or.inl ⟨y,yt,rfl⟩))

end Screening.Split.Recovery
