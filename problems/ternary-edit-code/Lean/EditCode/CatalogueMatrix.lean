import EditCode.CatalogueData
import EditCode.MatrixSearch

namespace EditCode.CatalogueMatrix
open CatalogueSearch (Slot Domains)
open CatalogueData (Bank Mid ends slot makeWord)

def quota (m : Matrix3) : CatalogueData.Quota :=
  fun s => Fin.ofNat 8 (m (ends s).1 (ends s).2)

def test (bank : Bank) (m : Matrix3) : Bool :=
  CatalogueSearch.solve (CatalogueData.problem bank (quota m)) 9 (List.finRange 9)
    (CatalogueData.initial bank (quota m))

def Envelope (bank : Bank) : Prop :=
  ∀ (k : Fin 8) (xs : List Mid),
    xs.Pairwise (fun a b => 3 ≤ editDistance (Four.digits a) (Four.digits b)) →
    xs.length = k.val →
    ∃ i : Nat, ∃ h : i < bank[k.val].entries.size, (bank[k.val].entries[i]).Perm xs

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

theorem complete_in (bank : Bank) (env : Envelope bank) {xs : List Word} (valid : ValidCode xs)
    (dom : Domains) (supports : ∀ s : Slot, ∀ i : Nat,
      ∀ h : i < bank[((quota (endMatrix xs)) s).val].entries.size,
      (bank[((quota (endMatrix xs)) s).val].entries[i]).Perm
        ((MatrixSearch.group xs (ends s)).map middleIndex) → dom[s.val].testBit i = true) :
    CatalogueSearch.solve (CatalogueData.problem bank (quota (endMatrix xs)))
      9 (List.finRange 9) dom = true := by
  classical
  let q := quota (endMatrix xs)
  let G := fun s : Slot => MatrixSearch.group xs (ends s)
  have opt (s : Slot) : ∃ i : Nat, ∃ h : i < bank[(q s).val].entries.size,
      (bank[(q s).val].entries[i]).Perm ((G s).map middleIndex) := by
    apply env
    · have hv : ValidCode (G s) := valid.sublist (List.filter_sublist ..)
      apply List.pairwise_map.mpr
      apply hv.imp_of_mem
      intro x y hx hy good
      have he := (beq_iff_eq.mp (List.mem_filter.mp hx).2).trans
        (beq_iff_eq.mp (List.mem_filter.mp hy).2).symm
      exact middle_compatible (congrArg Prod.fst he) (congrArg Prod.snd he) good
    · have cap := endMatrix_le_seven xs valid (ends s).1 (ends s).2
      simp only [q,quota,List.length_map,G,MatrixSearch.group_length,Fin.ofNat,Fin.val_mk]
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
  apply CatalogueSearch.solve_complete _ choice 9 (by decide)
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

theorem complete (bank : Bank) (env : Envelope bank) {xs : List Word} (valid : ValidCode xs) :
    test bank (endMatrix xs) = true :=
  complete_in bank env valid _ fun _ _ h _ => CatalogueData.live h

theorem excludes (bank : Bank) (env : Envelope bank) {m : Matrix3} (no : test bank m = false)
    {xs : List Word} (valid : ValidCode xs) : endMatrix xs ≠ m := by
  rintro rfl
  exact Bool.noConfusion ((complete bank env valid).symm.trans no)

end EditCode.CatalogueMatrix
