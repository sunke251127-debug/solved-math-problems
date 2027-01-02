import SplitPass

/-! A graph equality with multiplicity at least two forces the actual
chosen edges to be the required triples, even before padding. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

variable {mark : Finset α → α} {I : Finset α → Finset α}

def fibre (A : Fam α) (mark : Finset α → α) (I : Finset α → Finset α)
    (e : Finset α) := (A.filter (fun g => I g=e)).image mark

theorem fibre_size (c : Cut A mark I T T K 0) (e : Finset α) :
    (fibre A mark I e).card = mass A I e :=
  card_image_of_injOn (c.inj.mono (show (↑(A.filter (fun g => I g=e)) :
    Set (Finset α)) ⊆ A from filter_subset _ _))

theorem fibre_disjoint (c : Cut A mark I T T K 0) (n : e ≠ f) :
    Disjoint (fibre A mark I e) (fibre A mark I f) := by
  refine disjoint_left.mpr fun x p q => ?_
  obtain ⟨g,gp,rfl⟩ := mem_image.mp p
  obtain ⟨h,hp,eq⟩ := mem_image.mp q
  obtain ⟨ga,gi⟩ := mem_filter.mp gp
  obtain ⟨ha,hi⟩ := mem_filter.mp hp
  have w : h=g := c.inj ha ga eq
  exact n (gi.symm.trans ((congrArg I w.symm).trans hi))

theorem fibre_away (c : Cut A mark I T T K 0) (large : 2 ≤ mass A I e) :
    Disjoint (supp (A.image I)) (fibre A mark I e) := by
  refine disjoint_left.mpr fun x p q => ?_
  obtain ⟨g,gp,rfl⟩ := mem_image.mp q
  obtain ⟨ga,gi⟩ := mem_filter.mp gp
  obtain ⟨i,ip,xi⟩ := mem_biUnion.mp p
  obtain ⟨h,ha,rfl⟩ := mem_image.mp ip
  have eq : g=h := c.unique g ga h ha (c.inner h ha xi)
  subst h
  have small : A.filter (fun f => I f=e) ⊆ {g} := by
    intro f p
    obtain ⟨fa,fi⟩ := mem_filter.mp p
    have u : mark g ∈ I f := by rw [fi,← gi]; exact xi
    exact mem_singleton.mpr (c.unique g ga f fa (c.inner f fa u)).symm
  have low := card_le_card small
  rw [card_singleton] at low
  unfold Screening.Hits.mass at large
  omega

theorem extract (c : Cut A mark I T T K 0) (o : Optimum (A.image I) T (mass A I) s)
    (ht : 3 ≤ T.card) (hs : 1 ≤ s) :
    let U := supp (A.image I)
    let P := fibre A mark I
    U.card = T.card+best T.card s ∧
    Groups U T P (s+2-best T.card s) ∧ fan U T P ⊆ A := by
  obtain ⟨sub,eq,n,w⟩ := o
  obtain ⟨lo,hi⟩ := best_range ht hs
  have z := card_sdiff_add_card_eq_card sub
  rw [n] at z
  have mem (e) (p : e ∈ eligible (supp (A.image I)) T) : e ∈ A.image I := by
    exact (congrArg (fun E => e ∈ E) eq).mpr p
  refine ⟨by omega,⟨sub,by omega,by omega,by omega,?_,?_,?_⟩,?_⟩
  · intro e p
    exact (fibre_size c _).trans (w _ (mem e p))
  · intro e p
    have u := w e (mem e p)
    exact fibre_away c (by omega)
  · intro e _ f _ ne
    exact fibre_disjoint c ne
  · intro f p
    obtain ⟨e,_,y,yp,rfl⟩ := mem_fan.mp p
    obtain ⟨g,gp,rfl⟩ := mem_image.mp yp
    obtain ⟨ga,gi⟩ := mem_filter.mp gp
    have v : insert (mark g) e = g := by
      rw [← gi]
      apply Subset.antisymm (insert_subset (c.point _ ga).1 (c.inner _ ga))
      intro x xm
      by_cases h : x=mark g
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (c.outer _ ga _ xm h)
    exact v.symm ▸ ga

end Screening.Split.Recovery
