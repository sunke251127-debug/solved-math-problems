import PortCore

namespace Screening.Ports
open Finset
variable {K J : Type} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]
variable (g : Scheme K J) (C : ℕ) (e : K × J)

def allOther (e : K × J) : Finset J := univ.erase e.2

def isolate (g : Scheme K J) (C : ℕ) (e : K × J) : Status K J where
  U := (allOther e).image (fun j => g.u (e.1,j))
  V := univ.image (fun j => g.v (e.1,j))
  Z := {g.u e}
  D := {e.1}
  P := univ \ ((allOther e).image (fun j => (e.1,j)))
  paid := C

omit [Fintype K] [DecidableEq K] in
lemma countOther : (allOther e).card = Fintype.card J - 1 := by
  rw [allOther,card_erase_of_mem (mem_univ _),card_univ]

omit [Fintype K] in
lemma away : g.u e ∉ (allOther e).image (fun j => g.u (e.1,j)) := by
  intro h
  obtain ⟨j,y,z⟩ := mem_image.mp h
  exact (mem_erase.mp y).1 (g.iu e.1 z)

theorem isolateCost :
    cost (isolate g C e) = price (Fintype.card K) (Fintype.card J) C := by
  have hh := rank g e.1
  have hp : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨e.2⟩
  have hu := card_image_of_injective (allOther e) (g.iu e.1)
  have hv := card_image_of_injective (univ : Finset J) (g.iv e.1)
  have hi : Function.Injective (fun j : J => (e.1,j)) := by
    intro a b h
    exact congrArg Prod.snd h
  have hn : (missing (isolate g C e)).card = Fintype.card J - 1 := by
    have eq : missing (isolate g C e) = (allOther e).image (fun j => (e.1,j)) := by
      ext x
      simp [missing,isolate]
    rw [eq,card_image_of_injective _ hi,countOther]
  rw [missed] at hn
  have hu' : (isolate g C e).U.card = Fintype.card J - 1 :=
    hu.trans (countOther e)
  have hv' : (isolate g C e).V.card = Fintype.card J :=
    hv.trans card_univ
  have hd : (isolate g C e).D.card = 1 := card_singleton _
  have hz : (isolate g C e).Z.card = 1 := card_singleton _
  have hc : (isolate g C e).paid = C := rfl
  unfold cost price
  omega

theorem exactly (p : K × J) : active (isolate g C e) p ↔ p=e := by
  constructor
  · intro a
    have x : p.1=e.1 := mem_singleton.mp a.2
    have y : p.2=e.2 := by
      by_contra d
      apply (mem_sdiff.mp a.1).2
      exact mem_image.mpr ⟨p.2,mem_erase.mpr ⟨d,mem_univ _⟩,Prod.ext x.symm rfl⟩
    exact Prod.ext x y
  · rintro rfl
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,mem_singleton.mpr rfl⟩
    rintro h
    obtain ⟨i,m,z⟩ := mem_image.mp h
    exact (mem_erase.mp m).1 (congrArg Prod.snd z)

theorem clean : Clear g (isolate g C e) C := by
  refine ⟨le_rfl,Or.inr ⟨e.1,?_,?_,?_⟩,le_of_eq (card_singleton _),
          le_of_eq (card_singleton _),?_,?_⟩
  · intro x h
    obtain ⟨i,_,m⟩ := mem_image.mp h
    exact ⟨i,m⟩
  · intro x h
    obtain ⟨i,_,m⟩ := mem_image.mp h
    exact ⟨i,m⟩
  · intro x h
    exact ⟨e.2,(mem_singleton.mp h).symm⟩
  · intro x h
    rw [mem_singleton.mp h]
    exact away g e
  · intro p u a
    obtain ⟨i,m,h⟩ := mem_image.mp a
    constructor
    · intro v
      obtain ⟨j,_,w⟩ := mem_image.mp v
      have d := (g.induced p e.1 i j h.symm w.symm).1
      exact (mem_sdiff.mp u).2 (mem_image.mpr ⟨i,m,d.symm⟩)
    · intro d
      have z := (exactly g C e p).mp ⟨u,d⟩
      subst p
      exact away g e a

end Screening.Ports
