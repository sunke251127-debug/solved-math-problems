import CrossCases

/-! Aggregate any union of central classes, with a geometric
property supplied by the user. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {L M : List CenterCase} {r : CenterCase} {S : Stock} {v : List ℤ}
variable {A : Finset Pt} {n : ℕ}

theorem Tagged.rep_sublist (h : Tagged S v 11) (d : v.Nodup)
    (e : v.length=n) {P : Finset Pt → Prop} (w : ∀ A, Within S A ↔ P A) :
    ∃ f : Fin n → Finset Pt, Represents P f := by
  have nd : (S.map shortKey).Nodup := h.key.symm ▸ d
  rw [← e,← h.key,List.length_map]
  refine ⟨fun i => (S.get i).toFinset,?_⟩
  apply separated_complete
  · intro A B t x
    exact (w B).mp (((w A).mpr x).change t)
  · intro i
    exact (w _).mp ⟨_,List.get_mem _ i,Congruent.refl _⟩
  · intro i j c
    have z : shortKey (S.get i)=shortKey (S.get j) := by
      rw [short_exact (h.valid _ (List.get_mem _ i)).2,short_exact (h.valid _ (List.get_mem _ j)).2]
      exact congrArg Nat.cast c.short
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using z
  intro A p
  obtain ⟨B,b,t⟩ := (w _).mpr p
  obtain ⟨i,rfl⟩ := List.get_of_mem b
  exact ⟨i,t⟩

theorem valid_cases (p : ∀ r ∈ M, r.Test) :
    Tagged (M.flatMap CenterCase.shapes) (M.flatMap CenterCase.tags) 11 ∧
    (M.flatMap CenterCase.tags).length=(M.map CenterCase.count).sum := by
  induction M with
  | nil => exact ⟨⟨by simp,rfl⟩,rfl⟩
  | cons r M ih =>
    have h := p r List.mem_cons_self
    obtain ⟨v,t⟩ := ih (fun x m => p _ (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,List.flatMap_cons]
    refine ⟨h.1.add v,?_⟩
    rw [List.length_append,h.2.1,t,List.map_cons,List.sum_cons]

def FilterCases (L : List CenterCase) (g : CenterCase → Bool) (A : Finset Pt) :=
  ∃ r ∈ L, g r=true ∧ r.Family A

theorem CaseTable.group (p : CaseTable L) (g : CenterCase → Bool)
    (b : ((L.filter g).map CenterCase.count).sum=n) :
    ∃ f : Fin n → Finset Pt, Represents (FilterCases L g) f := by
  have sub : (L.filter g).Sublist L := List.filter_sublist
  obtain ⟨z,e⟩ := valid_cases (M:=L.filter g) (fun r m => p.test _ (sub.subset m))
  refine z.rep_sublist (p.keys.sublist (sub.flatMap CenterCase.tags)) (e.trans b) ?_
  intro A
  constructor
  · rintro ⟨B,m,h⟩
    obtain ⟨r,t,w⟩ := List.mem_flatMap.mp m
    obtain ⟨i,j⟩ := List.mem_filter.mp t
    exact ⟨_,i,j,(p.membership i).mpr ⟨B,w,h⟩⟩
  rintro ⟨r,i,j,h⟩
  obtain ⟨B,m,w⟩ := (p.membership i).mp h
  exact ⟨B,List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨i,j⟩,m⟩,w⟩

end Hex.Honey.Grow
