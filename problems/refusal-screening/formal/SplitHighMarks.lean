import SplitHighPadding
import PackSpan

/-! Take a minimum spanning subfamily of a capped packing. Its private
marks lie outside the support of the resulting graph. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane Screening.Split.Ordering Screening.Split.Recovery
variable {α : Type} [LinearOrder α] {T S e f X : Finset α} {a b x y : α}
variable {H G A E : Fam α} {I : Finset α → Finset α} {z : Finset α → α}
variable {t s c K : ℕ} {m : Finset α → ℕ}


def Marked (A : Fam α) (z : Finset α → α) (I : Finset α → Finset α) (K : ℕ) :=
  Cut A z I (supp (A.image I)) (supp (A.image I)) K 0

theorem cut_capped (p : Marked A z I K) (cap : Packing.Capped A 2 c) :
    ∀ i ∈ A.image I, Screening.Hits.mass A I i ≤ c := by
  intro i m
  have s : A.filter (fun e => I e=i) ⊆ Packing.cone A i := by
    intro e u
    obtain ⟨h,eq⟩ := mem_filter.mp u
    exact Packing.mem_cone.mpr ⟨h,eq ▸ (Cut.inner p e h)⟩
  exact (card_le_card s).trans (cap i ((Cut.cover p) i m).1)

theorem mark_triples (all : ∀ e ∈ G, e.card=3)
    (minT : Minimum G T) (ht : 3 ≤ T.card) (hs : 1 ≤ s)
    (tag : Tagged G (T.card+s-1)) :
    ∃ A ⊆ G, ∃ z I, Marked A z I (T.card+s) ∧
      (∀ i ∈ A.image I, Screening.Hits.mass A I i ≤ s+1) ∧
      (supp G).card ≤ total (A.image I) (Screening.Hits.mass A I) := by
  have small : ∀ x ∈ supp G, appears G (T.card+s) x := by
    intro x p
    have h := onto tag p
    rw [Nat.sub_add_cancel (show 1 ≤ T.card+s by omega)] at h
    exact h
  obtain ⟨O,sub,u,b⟩ := Packing.spanning (k:=2) G (by decide) hs all minT.2 small
  let P := O.powerset.filter (fun A => supp G ⊆ supp A)
  have first : O ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,(by rw [u])⟩
  obtain ⟨A,p,h⟩ := P.exists_min_image card ⟨O,first⟩
  have ao := mem_powerset.mp (mem_filter.mp p).1
  have ag := ao.trans sub
  have cov := (mem_filter.mp p).2
  have best : ∀ e ∈ A, ∃ v ∈ e, ∀ f ∈ A, v ∈ f → e=f := by
    intro e m
    have bad : ¬ supp G ⊆ supp (A.erase e) := by
      intro g
      have sm : A.erase e ∈ P :=
        mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ao),g⟩
      exact (card_erase_lt_of_mem m).not_ge (h _ sm)
    obtain ⟨v,vg,n⟩ := not_subset.mp bad
    have z (f : Finset α) (fm : f ∈ A) (vf : v ∈ f) : e=f := by
      by_contra ne
      exact n (in_supp (mem_erase.mpr ⟨Ne.symm ne,fm⟩) vf)
    obtain ⟨f,g,x⟩ := mem_biUnion.mp (cov vg)
    exact ⟨v,(z _ g x).symm ▸ x,z⟩
  obtain ⟨v,_⟩ := card_pos.mp (show 0<T.card by omega)
  haveI : Nonempty α := ⟨v⟩
  choose! z zm unique using best
  let I := fun e : Finset α => e.erase (z e)
  have sz (e : Finset α) (m : e ∈ A) : (I e).card=2 := by
    rw [show I e=e.erase (z e) by rfl,card_erase_of_mem (zm _ m),all e (ag m)]
  have ca : Packing.Capped A 2 (s+1) := by
    intro i y
    have z : Packing.cone A i ⊆ Packing.cone O i := by
      intro e p
      obtain ⟨x,h⟩ := Packing.mem_cone.mp p
      exact Packing.mem_cone.mpr ⟨ao x,h⟩
    exact (card_le_card z).trans (b i y)
  have cut : Marked A z I (T.card+s) := by
    refine ⟨fun e m => ⟨zm _ m,?_⟩,unique,sz,fun e _ => erase_subset _ _,
      fun _ _ _ p n => mem_erase.mpr ⟨n,p⟩,?_,?_⟩
    · intro p
      obtain ⟨i,mi,u⟩ := mem_biUnion.mp p
      obtain ⟨f,fm,rfl⟩ := mem_image.mp mi
      have eq := unique e m f fm (mem_erase.mp u).2
      exact (mem_erase.mp u).1 (congrArg z eq)
    · intro e m
      obtain ⟨x,xm⟩ := card_pos.mp (show 0 < (I e).card by rw [sz e m];decide)
      exact ⟨x,in_supp (mem_image_of_mem I m) xm,xm⟩
    · intro e m
      obtain ⟨B,k,d,test⟩ := tag e (ag m)
      exact ⟨B,by omega,Nat.zero_le _,d,test.down (fun _ q =>
        mem_erase.mpr ⟨(mem_erase.mp q).1,ag (mem_erase.mp q).2⟩)⟩
  refine ⟨A,ag,z,I,cut,cut_capped cut ca,?_⟩
  have z1 := (card_le_card (cov.trans (Cut.union cut))).trans (card_union_le _ _)
  have z2 : (A.image z).card ≤ A.card := card_image_le
  have z3 := mass_sum A I
  unfold total
  omega

end Screening.Split.High
