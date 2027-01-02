import SplitAll

/-! Recovering the core, the private groups and every minimum
transversal of an equality family from the family alone. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs


variable {α : Type} [LinearOrder α] {T X S e : Finset α} {H : Fam α}
  {m s : ℕ} {P : Finset α → Finset α}

theorem minima (a : Groups X T P m) (b : Between H X T P)
    (sz : X.card = T.card+best T.card s) (cost : X.card+m=T.card+s+2)
    (mp : 2 ≤ m) (hs : 1 ≤ s) (S : Finset α) :
    Minimum H S ↔ S=T ∨ (2*s ≤ T.card ∧ ∃ x ∈ T, S=X.erase x) := by
  have w := between_min a b
  constructor
  · intro c
    have eq := le_antisymm (c.2 _ w.1) (w.2 _ c.1)
    have u := (small_list a b cost mp S).mp ⟨minimum_minimal c,by omega⟩
    rcases u with rfl|⟨x,xt,rfl⟩|⟨e,p,rfl⟩
    · exact Or.inl rfl
    · have k := card_erase_add_one (a.sub xt)
      right
      refine ⟨?_,x,xt,rfl⟩
      unfold best at sz
      omega
    · have k := proposed_size a p cost
      omega
  · rintro (rfl|⟨ht,x,xt,rfl⟩)
    · exact w
    · have k := card_erase_add_one (a.sub xt)
      have l : (X.erase x).card=T.card := by unfold best at sz;omega
      exact ⟨(omit_min a b xt).1,fun R p => l.le.trans (w.2 _ p)⟩

theorem core (a : Groups X T P m) (b : Between H X T P) (mp : 2 ≤ m) :
    X = (supp H).filter (fun x => 2 ≤ (incident H x).card) := by
  ext x
  constructor
  · intro xm
    have q : ∃ e ∈ eligible X T, x ∈ e := by
      by_cases u : x ∈ T
      · have p := a.ht
        have o := a.few
        obtain ⟨y,ym,n⟩ := exists_mem_notMem_of_card_lt_card
          (show ({x} : Finset α).card < X.card by rw [card_singleton];omega)
        exact ⟨{x,y},eligible_mk a.sub u ym
          (fun eq => n (mem_singleton.mpr eq.symm)),by simp⟩
      obtain ⟨y,ym⟩ := card_pos.mp a.ht
      exact ⟨{y,x},eligible_mk a.sub ym xm (fun eq => u (eq ▸ ym)),by simp⟩
    obtain ⟨i,p,xi⟩ := q
    obtain ⟨z,zp⟩ := a.some p
    have every (z : α) (zm : z ∈ P i) : insert z i ∈ H :=
      b.1 (mem_fan.mpr ⟨i,p,z,zm,rfl⟩)
    have sub : (P i).image (fun z => insert z i) ⊆ incident H x := by
      intro e n
      obtain ⟨y,yq,rfl⟩ := mem_image.mp n
      exact mem_filter.mpr ⟨every y yq,mem_insert_of_mem xi⟩
    have inj : Set.InjOn (fun z => insert z i) (P i : Set α) := by
      intro u um v _ eq
      change insert u i = insert v i at eq
      have uv : u ∈ insert v i := by rw [← eq];simp
      exact (mem_insert.mp uv).resolve_right (fun ui =>
        disjoint_left.mp (a.away i p) ((mem_eligible.mp p).1 ui) um)
    refine mem_filter.mpr ⟨High.in_supp (every _ zp) (mem_insert_of_mem xi),?_⟩
    have n := card_le_card sub
    rw [card_image_of_injOn inj,a.size _ p] at n
    exact mp.trans n
  · intro xm
    obtain ⟨p,c⟩ := mem_filter.mp xm
    by_contra n
    obtain ⟨f,fm,xf⟩ := mem_biUnion.mp p
    rcases b.2 _ fm with v|v
    · obtain ⟨i,ip,z,zp,rfl⟩ := mem_fan.mp v
      have eq := (mem_insert.mp xf).resolve_right (fun h => n ((mem_eligible.mp ip).1 h))
      subst x
      have sub : incident H z ⊆ {insert z i} := by
        intro g m
        obtain ⟨p,q⟩ := mem_filter.mp m
        exact mem_singleton.mpr (exclusive a b ip zp p q)
      have le := c.trans (card_le_card sub)
      simp at le
    · exact n (v.1 xf)

theorem read_group (a : Groups X T P m) (b : Between H X T P)
    (p : e ∈ eligible X T) (z : α) :
    z ∈ P e ↔ z ∉ X ∧ insert z e ∈ H := by
  constructor
  · intro q
    exact ⟨fun y => disjoint_left.mp (a.away _ p) y q,b.1 (mem_fan.mpr ⟨e,p,z,q,rfl⟩)⟩
  rintro ⟨n,h⟩
  rcases b.2 _ h with k|k
  · obtain ⟨i,ip,y,yp,eq⟩ := mem_fan.mp k
    have zm : z ∈ insert y i := by rw [eq];simp
    have zy := (mem_insert.mp zm).resolve_right (fun m => n ((mem_eligible.mp ip).1 m))
    subst y
    have q := congrArg (fun f : Finset α => f.erase z) eq
    dsimp only at q
    rw [erase_insert (fun m => n ((mem_eligible.mp ip).1 m)),
      erase_insert (fun m => n ((mem_eligible.mp p).1 m))] at q
    exact q ▸ yp
  · exact (n (k.1 (mem_insert_self _ _))).elim

end Screening.Split.Recovery
