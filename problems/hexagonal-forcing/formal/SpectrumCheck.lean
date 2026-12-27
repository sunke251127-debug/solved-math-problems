import LinkOrder
import FrontDAG
import Mass
import DiskFlat

/-! Soundness of a spectrum certificate, starting from a literal cell list. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
variable {h n m d k : ℕ} {A : Finset Pt} {L : List Pt} {p : Poly}

structure Report (L : List Pt) (h : ℕ) (p : Poly) : Prop where
  valid : Hexagonal L.toFinset
  matched : HasPerfect L.toFinset
  size : L.toFinset.card=h
  value : forcing L.toFinset=Poly.first p
  bins : ∀ j, frequency L.toFinset j=Poly.atD p j
  count : (maxima L.toFinset).card=Poly.total p

theorem Report.best (a : Report L h p) (x : h=H k) (y : Poly.first p=k) :
    Optimal L.toFinset k :=
  ⟨a.valid,a.matched,a.value.trans y,a.size.trans x⟩

theorem Report.reject (a : Report L h p) (b : Poly.first p ≠ k) : ¬ Optimal L.toFinset k :=
  fun v => b (a.value.symm.trans v.2.2.1)

def Layout.lists (T : Layout h) (L : List Pt) : Prop :=
  L.length=h ∧ ∀ i : Fin h, L[i.val]?=some (T.cell i)

theorem validate (T : QuotientData h n m d) (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (rows : List (Row m)) (pos : 0 < h) (points : T.toLayout.lists L)
    (shell : T.Correct) (ok : T.Good) (law : R.legal) (paths : T.links.accounts R hop)
    (cert : R.certify p rows=true) (live : 0 < Poly.total p) : Report L h p := by
  have disk := T.toLayout.shell pos shell
  obtain ⟨A,z,eq,f⟩ := disk.flat
  have e : A=L.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x a
      have b : T.inside x := by rw [eq];exact a
      obtain ⟨i,rfl⟩ := b
      exact List.mem_toFinset.mpr (List.mem_of_getElem? (points.2 i))
    exact (List.toFinset_card_le (l:=L)).trans (points.1.trans z.symm).le
  subst A
  let C := T.code ok disk eq law paths
  have bins (j) := (C.distribution j).trans (R.checked law cert j)
  refine ⟨flat_iff_holeFree.mp f,?_,z,?_,bins,mass_of_bins C bins⟩
  · have v := T.toMesh.physical ok.valid
    refine ⟨T.patch.M,?_⟩
    rw [← eq]
    exact v
  apply forcing_of_bins
  · rw [bins]
    exact Poly.at_first p live
  intro j a
  exact (bins j).trans (Poly.under p j a)

end Hex.Honey
