import EditCode.GPUCertificate
import EditCode.Catalogue

namespace EditCode.GPU
open CatalogueSearch (Slot Domains)
open CatalogueData (Mid ends slot makeWord)
open Catalogue (bank)

private theorem in_slot {w : Word} {s : Slot} (hw : MatrixSearch.cell w = ends s) : slot w = s := by
  have f := congrArg Prod.fst hw
  have l := congrArg Prod.snd hw
  apply Fin.ext
  simp only [MatrixSearch.cell, ends, slot] at f l ⊢
  have fv := congrArg Fin.val f
  have lv := congrArg Fin.val l
  dsimp only at fv lv
  omega

private theorem different {c : List Word} (hc : ValidCode c)
    {x y : Word} (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y) : Compatible x y := by
  induction c with
  | nil => simp at hx
  | cons a as ih =>
    have ⟨ha,ht⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact ha y ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact (ha x hx).symm
      · exact ih ht hx hy


theorem model_of_code {xs : List Word} (valid : ValidCode xs) (dom : Domains)
    (supports : ∀ s : Slot, ∀ i : Nat, ∀ h : i < bank[((CatalogueMatrix.quota (endMatrix xs)) s).val].entries.size,
      (bank[((CatalogueMatrix.quota (endMatrix xs)) s).val].entries[i]).Perm
        ((MatrixSearch.group xs (ends s)).map middleIndex) → dom[s.val].testBit i = true) :
    ∃ m : Model (CatalogueData.problem bank (CatalogueMatrix.quota (endMatrix xs))) (List.finRange 9) dom,
      ∀ s : Slot, m.choice s < bank[((CatalogueMatrix.quota (endMatrix xs)) s).val].entries.size := by
  classical
  let q := CatalogueMatrix.quota (endMatrix xs)
  let G := fun s : Slot => MatrixSearch.group xs (ends s)
  have opt (s : Slot) : ∃ i : Nat, ∃ h : i < bank[(q s).val].entries.size,
      (bank[(q s).val].entries[i]).Perm ((G s).map middleIndex) := by
    apply Catalogue.envelope
    · have hv : ValidCode (G s) := valid.sublist (List.filter_sublist ..)
      apply List.pairwise_map.mpr
      apply hv.imp_of_mem
      intro x y hx hy good
      have he := (beq_iff_eq.mp (List.mem_filter.mp hx).2).trans
        (beq_iff_eq.mp (List.mem_filter.mp hy).2).symm
      exact middle_compatible (congrArg Prod.fst he) (congrArg Prod.snd he) good
    · have cap := endMatrix_le_seven xs valid (ends s).1 (ends s).2
      simp only [q,CatalogueMatrix.quota,List.length_map,G,MatrixSearch.group_length,Fin.ofNat,Fin.val_mk]
      rw [Nat.mod_eq_of_lt (by omega)]
  let choice := fun s => Classical.choose (opt s)
  have bound (s : Slot) : choice s < bank[(q s).val].entries.size :=
    Classical.choose (Classical.choose_spec (opt s))
  have permutation (s : Slot) :
      (bank[(q s).val].entries[choice s]'(bound s)).Perm ((G s).map middleIndex) :=
    Classical.choose_spec (Classical.choose_spec (opt s))
  have hmem (s : Slot) (v : Mid) (hv : v ∈ bank[(q s).val].entries[choice s]'(bound s)) :
      makeWord s v ∈ xs ∧ slot (makeWord s v) = s := by
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((permutation s).mem_iff.mp hv)
    have pos := List.mem_filter.mp hw
    have lab := in_slot (beq_iff_eq.mp pos.2)
    have word : makeWord s v = w := by rw [← eq,← lab]; exact CatalogueData.restore w
    simpa [word] using And.intro pos.1 lab

  suffices ex : ∃ m : Model (CatalogueData.problem bank q) (List.finRange 9) dom, m.choice = choice by
    obtain ⟨m,eq⟩ := ex
    exact ⟨m,fun s => eq ▸ bound s⟩
  refine ⟨⟨choice,by decide,?_,?_⟩,rfl⟩
  · intro s _
    exact supports s _ (bound s) (permutation s)
  · intro s _ t _ st w hw
    rw [CatalogueData.selected (bound s)] at hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    apply CatalogueData.accepted (bound t)
    intro z hz
    have a := hmem s v hv
    have b := hmem t z hz
    apply different valid a.1 b.1
    intro eq
    exact st (a.2.symm.trans ((congrArg slot eq).trans b.2))


theorem anchored_model {xs : List Word} (valid : ValidCode xs) (s : Slot) (v : Mid)
    (mem : v ∈ (MatrixSearch.group xs (ends s)).map middleIndex)
    (least : ∀ w ∈ (MatrixSearch.group xs (ends s)).map middleIndex, v ≤ w) :
    ∃ m : Model (CatalogueData.problem bank (CatalogueMatrix.quota (endMatrix xs))) (List.finRange 9)
      (Catalogue.anchoredDomains (endMatrix xs) s v),
      ∀ t : Slot, m.choice t < bank[((CatalogueMatrix.quota (endMatrix xs)) t).val].entries.size := by
  apply model_of_code valid
  intro t i h perm
  by_cases eq : t = s
  · subst t
    simp only [Catalogue.anchoredDomains, Vector.getElem_set_self]
    rw [CatalogueData.signature_at]
    · simp only [Array.getElem_toList, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
        decide_eq_true_eq]
      exact ⟨perm.mem_iff.mpr mem, fun w hw => least w (perm.mem_iff.mp hw)⟩
    · simpa using h
  · have ne : s.val ≠ t.val := fun e => eq (Fin.ext e.symm)
    simp only [Catalogue.anchoredDomains,Vector.getElem_set_ne s.isLt t.isLt ne]
    exact CatalogueData.live h


end EditCode.GPU
