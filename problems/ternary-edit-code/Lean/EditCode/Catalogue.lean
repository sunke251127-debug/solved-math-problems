import EditCode.CatalogueMatrix
import EditCode.FourCatalogue

namespace EditCode.Catalogue

def bank : CatalogueData.Bank := Vector.ofFn fun k =>
  CatalogueData.buildCatalog (FourCatalogue.vertices k.val)

theorem envelope : CatalogueMatrix.Envelope bank := by
  intro k xs h len
  obtain ⟨i,perm⟩ := FourCatalogue.complete h len
  have hsize : i.val < bank[k.val].entries.size := by
    simpa only [bank,Vector.getElem_ofFn,CatalogueData.buildCatalog] using i.isLt
  refine ⟨i.val,hsize,?_⟩
  simpa only [bank,Vector.getElem_ofFn,CatalogueData.buildCatalog] using perm.symm

def test := CatalogueMatrix.test bank

theorem excludes {m : Matrix3} (no : test m = false) {xs : List Word} (hc : ValidCode xs) :
    endMatrix xs ≠ m := CatalogueMatrix.excludes bank envelope no hc

/-- Domain restriction used when measuring or certifying one least middle word of a cell. -/
def anchoredDomains (m : Matrix3) (s : CatalogueSearch.Slot) (v : Four.Vertex) : CatalogueSearch.Domains :=
  let q := CatalogueMatrix.quota m
  let original := CatalogueData.initial bank q
  let d := bank[(q s).val].entries
  let part := CatalogueData.signature (fun c : List Four.Vertex =>
    c.contains v && c.all (fun w => decide (v ≤ w))) d.toList
  original.set s.val part

def anchorTest (m : Matrix3) (s : CatalogueSearch.Slot) (v : Four.Vertex) : Bool :=
  CatalogueSearch.solve (CatalogueData.problem bank (CatalogueMatrix.quota m)) 9 (List.finRange 9)
    (anchoredDomains m s v)

theorem anchor_complete {xs : List Word} (valid : ValidCode xs) (s : CatalogueSearch.Slot)
    (v : Four.Vertex) (mem : v ∈ (MatrixSearch.group xs (CatalogueData.ends s)).map middleIndex)
    (least : ∀ w ∈ (MatrixSearch.group xs (CatalogueData.ends s)).map middleIndex, v ≤ w) :
    anchorTest (endMatrix xs) s v = true := by
  apply CatalogueMatrix.complete_in bank envelope valid
  intro t i h perm
  by_cases eq : t = s
  · subst t
    simp only [anchoredDomains, Vector.getElem_set_self]
    rw [CatalogueData.signature_at]
    · simp only [Array.getElem_toList, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
        decide_eq_true_eq]
      exact ⟨perm.mem_iff.mpr mem, fun w hw => least w (perm.mem_iff.mp hw)⟩
    · simpa using h
  · have ne : s.val ≠ t.val := fun e => eq (Fin.ext e.symm)
    simp only [anchoredDomains,Vector.getElem_set_ne s.isLt t.isLt ne]
    exact CatalogueData.live h

theorem excludes_of_anchors {m : Matrix3} (s : CatalogueSearch.Slot)
    (positive : 0 < m (CatalogueData.ends s).1 (CatalogueData.ends s).2)
    (check : ∀ v : Four.Vertex, anchorTest m s v = false)
    {xs : List Word} (valid : ValidCode xs) : endMatrix xs ≠ m := by
  rintro rfl
  let vs := (MatrixSearch.group xs (CatalogueData.ends s)).map middleIndex
  have ne : vs ≠ [] := by
    intro empty
    have n := congrArg List.length empty
    simp [vs,MatrixSearch.group_length] at n
    omega
  let values := vs.map Fin.val
  have nonempty : values ≠ [] := by simpa [values] using ne
  obtain ⟨v,mem,sm⟩ := List.mem_map.mp (List.min_mem nonempty)
  have yes := anchor_complete valid s v mem (by
    intro w hw
    change v.val ≤ w.val
    rw [sm]
    exact List.min_le_of_mem (l := values) (List.mem_map.mpr ⟨w,hw,rfl⟩))
  rw [check v] at yes
  contradiction

end EditCode.Catalogue
