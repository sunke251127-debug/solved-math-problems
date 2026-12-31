import TripleBuild

/-! Explicit lower construction on exactly the claimed number of points.
Unused labels are not needed, including at K=t or t=1. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane

theorem group_construction {K t m : ℕ} (ht : 0<t) (top : t≤K)
    (hm : 0<m) (cap : m≤K-t+1) :
    ∃ (H : Fam (Fin (groupValue K t m))) (T : Finset (Fin (groupValue K t m))),
      Ranked H 3 ∧ Minimum H T ∧ T.card=t ∧ (unionMin H K).card=groupValue K t m := by
  classical
  let n := groupValue K t m
  let h := K+2-m
  have hlt : t<h := by unfold h;omega
  have hc : h=K-m+2 := by unfold h;omega
  have hn : h≤n := Nat.le_add_right _ _
  obtain ⟨U,_,uc⟩ := exists_subset_card_eq (s:=univ (α:=Fin n)) (n:=h) (by simpa using hn)
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (s:=U) (n:=t) (by omega)
  let E := eligible U T
  have ec : E.card = capacity t (K-m) := by
    have w := card_eligible (b:=K-m) sub (by omega) (by omega) (by omega)
    rw [tc] at w
    exact w
  have eq : Fintype.card (Fin m × ↥E) ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ U)]
    simp [ec,uc,n,groupValue,h]
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset eq
  let P (i : Finset (Fin n)) : Finset (Fin n) :=
    if p : i ∈ E then univ.image (fun j => f (j,⟨i,p⟩)) else ∅
  have mem (i) (p : i ∈ E) (x) : x ∈ P i ↔ ∃ j, f (j,⟨i,p⟩)=x := by simp [P,p]
  have a : Groups U T P m := by
    refine ⟨sub,by omega,by omega,hm,?_,?_,?_⟩
    · intro i p
      change i ∈ E at p
      dsimp [P]
      rw [dif_pos p,card_image_of_injective _ (by
        intro u v d
        exact congrArg Prod.fst (f.injective d))]
      simp
    · intro i p
      refine disjoint_left.mpr fun x xu xi => ?_
      obtain ⟨j,rfl⟩ := (mem i p x).mp xi
      exact (mem_sdiff.mp (hf ⟨_,rfl⟩)).2 xu
    · intro i p g q ne
      refine disjoint_left.mpr fun x xi xg => ?_
      obtain ⟨j,rfl⟩ := (mem i p x).mp xi
      obtain ⟨l,b⟩ := (mem g q _).mp xg
      exact ne (congrArg Subtype.val (congrArg Prod.snd (f.injective b.symm)))
  refine ⟨fan U T P,T,fan_rank _ _ _,a.minimum,tc,le_antisymm (by simpa using card_le_univ (unionMin (fan U T P) K)) ?_⟩
  have tag := a.tag (K:=K) (by omega)
  have incl : supp (fan U T P) ⊆ unionMin (fan U T P) K := by
    intro x xm
    apply mem_unionMin.mpr
    have p := onto tag xm
    rw [Nat.sub_add_cancel (show 1≤K by omega)] at p
    exact p
  have ub := a.support.trans (card_le_card incl)
  change U.card + m*E.card ≤ _ at ub
  rw [ec,uc] at ub
  exact ub

theorem profile_lower {K t : ℕ} (ht : 0<t) (top : t≤K) :
    ∃ (H : Fam (Fin (profile K t))) (T : Finset (Fin (profile K t))),
      Ranked H 3 ∧ Minimum H T ∧ T.card=t ∧ (unionMin H K).card=profile K t := by
  let Q := range (K-t+1)
  obtain ⟨j,p,mx⟩ := Q.exists_max_image (fun i => groupValue K t (i+1))
    ⟨0,mem_range.mpr (by omega)⟩
  have hi := mem_range.mp p
  have e : profile K t = groupValue K t (j+1) :=
    le_antisymm (Finset.sup_le mx) (below_profile (by omega) (by omega))
  rw [e]
  exact group_construction ht top (by omega) (by omega)

end Screening.Hits
