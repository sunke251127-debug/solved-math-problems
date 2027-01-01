import GroveIndex

/-! A finite set of exactly the full records with more than one grouping. Filtering is by the existence of actual boards. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

def Mixed (n : ℕ) (T : Multiset ℕ) := ∃ Z, AmbiguousRecord (degree n) Z T

noncomputable def cover (n : ℕ) := (catalogue n).toFinset.image (recover n)
noncomputable def census (n : ℕ) := (cover n).filter (Mixed n)

theorem covered (p : Mixed n T) : T ∈ cover n := by
  obtain ⟨Z,r⟩ := p
  obtain ⟨l,x,y,z,U,K,d,_,h⟩ := describe (by unfold degree;omega) r
  have g : l=n := by unfold degree at d;omega
  subst l
  let t : Index := (x,y,z,number (n+1) U)
  have a : Reaches n t T := ⟨_,_,h,rfl⟩
  have b : t ∈ catalogue n := index_mem.mpr ⟨h.valid,h.order,_,h.plant,rfl⟩
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr b,a.back⟩

theorem census_in : T ∈ census n ↔ Mixed n T := by
  rw [census,mem_filter]
  exact ⟨And.right,fun p => ⟨covered p,p⟩⟩

theorem census_bound (n : ℕ) : (census n).card≤(catalogue n).length := by
  have g : (census n).card≤(cover n).card := card_le_card (filter_subset _ _)
  have h : (cover n).card≤(catalogue n).toFinset.card := card_image_le
  exact g.trans (h.trans (List.toFinset_card_le _))

theorem census_witness (A : Finset (Multiset ℕ)) (p : ∀ T ∈ A, Mixed n T)
    (h : (catalogue n).length≤A.card) : census n=A := by
  exact (eq_of_subset_of_card_le (fun t m => census_in.mpr (p t m))
    ((census_bound n).trans h)).symm

end Forests
end Hex.Honey
