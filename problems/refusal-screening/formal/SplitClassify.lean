import SplitForced

/-! The only possible additional edges are triples inside the core
meeting the prescribed minimum transversal. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

def Between (H : Fam α) (X T : Finset α) (P : Finset α → Finset α) : Prop :=
  fan X T P ⊆ H ∧
    ∀ f ∈ H, f ∈ fan X T P ∨ (f ⊆ X ∧ f.card=3 ∧ ∃ x ∈ f, x ∈ T)

def Pass (H : Fam α) (X T : Finset α) (P : Finset α → Finset α) : Prop :=
  ∀ e ∈ eligible X T, Meets H (proposal X P e)

theorem two_points (a : Groups X T P m) (big : 4 ≤ X.card)
    (test : Pass H X T P) (r : Ranked H 3) (fm : f ∈ H)
    (xf : x ∈ f) (xt : x ∈ T) : ∃ y ∈ X, y ∈ f ∧ x ≠ y := by
  classical
  by_contra! h
  have pairs (y : α) (p : y ∈ X.erase x) : ({x,y} : Finset α) ∈ eligible X T :=
    eligible_mk a.sub xt (mem_erase.mp p).2 (Ne.symm (mem_erase.mp p).1)
  have z : ∀ y ∈ X.erase x, ∃ u ∈ f.erase x, u ∈ P {x,y} := by
    intro y p
    have w := pairs y p
    obtain ⟨u,uf,up⟩ := test _ w _ fm
    rcases mem_union.mp up with g|g
    · obtain ⟨ux,no⟩ := mem_sdiff.mp g
      exact (no (mem_insert.mpr (Or.inl (h u ux uf).symm))).elim
    · have ne : u ≠ x := by
        intro eq
        exact disjoint_left.mp (a.away _ w) (eq.symm ▸ a.sub xt) g
      exact ⟨u,mem_erase.mpr ⟨ne,uf⟩,g⟩
  haveI : Nonempty α := ⟨x⟩
  choose! v small marks using z
  have inj : Set.InjOn v (X.erase x) := by
    intro y p u q same
    by_contra ne
    have d := a.diff _ (pairs y p) _ (pairs u q) (spoke_ne (mem_erase.mp p).1 ne)
    exact disjoint_left.mp d (marks _ p) (same.symm ▸ marks _ q)
  have le : (X.erase x).card ≤ (f.erase x).card := card_le_card_of_injOn v small inj
  rw [card_erase_of_mem (a.sub xt),card_erase_of_mem xf] at le
  have cap := r f fm
  omega

theorem classify (a : Groups X T P m) (big : 4 ≤ X.card)
    (test : Pass H X T P) (r : Ranked H 3) (hit : Meets H T) (sub : fan X T P ⊆ H) :
    Between H X T P := by
  refine ⟨sub,?_⟩
  intro f fm
  obtain ⟨x,xf,xt⟩ := hit f fm
  obtain ⟨y,yx,yf,ne⟩ := two_points a big test r fm xf xt
  have p := eligible_mk a.sub xt yx ne
  obtain ⟨u,uf,up⟩ := test _ p _ fm
  have ex := (mem_eligible.mp p).1
  have un : u ∉ ({x,y} : Finset α) := by
    rcases mem_union.mp up with q|q
    · exact (mem_sdiff.mp q).2
    · exact fun m => disjoint_left.mp (a.away _ p) (ex m) q
  have tr : (insert u ({x,y} : Finset α)).card=3 := by
    rw [card_insert_of_notMem un,(mem_eligible.mp p).2.1]
  have eq : insert u ({x,y} : Finset α) = f := eq_of_subset_of_card_le
    (insert_subset uf (insert_subset xf (singleton_subset_iff.mpr yf))) ((r f fm).trans tr.ge)
  rcases mem_union.mp up with q|q
  · right
    refine ⟨?_,by rw [← eq];exact tr,x,xf,xt⟩
    rw [← eq]
    exact insert_subset (mem_sdiff.mp q).1 ex
  · exact Or.inl (mem_fan.mpr ⟨_,p,u,q,eq⟩)

theorem exclusive (a : Groups X T P m) (b : Between H X T P)
    (p : e ∈ eligible X T) (u : z ∈ P e) (fm : f ∈ H) (zf : z ∈ f) :
    f=insert z e := by
  have out : z ∉ X := fun h => disjoint_left.mp (a.away _ p) h u
  rcases b.2 _ fm with q|q
  · obtain ⟨i,j,y,w,rfl⟩ := mem_fan.mp q
    rcases mem_insert.mp zf with rfl|g
    · have eq : e=i := by
        by_contra n
        exact disjoint_left.mp (a.diff e p i j n) u w
      rw [eq]
    · exact (out ((mem_eligible.mp j).1 g)).elim
  · exact (out (q.1 zf)).elim

end Screening.Split.Recovery
