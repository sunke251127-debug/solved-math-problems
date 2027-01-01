import ObserveLower

namespace Screening.Observation
open Finset
variable {ι : Type}

def scan : List ι → Query ι
  | [] => .leaf
  | i::l => .node {i} true (scan l) (scan l)

theorem scan_length (l : List ι) : depth (scan l) = l.length := by
  induction l <;> simp_all [depth, scan]

theorem scan_data (l : List ι) (x y : ι → Bool) (a : same (scan l) x y) :
    ∀ i ∈ l, x i=y i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [scan,same,asks,mem_singleton,forall_eq] at a
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · rcases a with ⟨u,v,_⟩|⟨u,v,_⟩
      · exact u.trans v.symm
      cases p : x i <;> cases r : y i <;> simp_all
    rcases a with ⟨_,_,s⟩|⟨_,_,s⟩ <;> exact ih s i h

variable [DecidableEq ι] [Fintype ι]

theorem scan_identifies (z : ι) (x y : ι → Bool)
    (h : mass univ x=mass univ y)
    (u : same (scan (univ.erase z).toList) x y) : x=y := by
  have e : ∀ i ∈ univ.erase z, x i=y i :=
    fun i hi => scan_data _ x y u i (mem_toList.mpr hi)
  rw [mass_drop (mem_univ z) x,mass_drop (mem_univ z) y,mass_more e] at h
  funext i
  by_cases p : i=z
  · subst i
    cases f : x z <;> cases g : y z <;> simp_all
  exact e i (mem_erase.mpr ⟨p,mem_univ i⟩)

theorem homogeneous_tight {m : ℕ} (size : Fintype.card ι = 2*m) (z : ι) :
    ∃ q : Query ι, depth q=2*m-1 ∧
       (∀ x y : ι → Bool, mass univ x=m → mass univ y=m → same q x y → x=y) ∧
       ∀ q' : Query ι, (∀ x y : ι → Bool, mass univ x=m → mass univ y=m →
         same q' x y → x=y) → depth q ≤ depth q' := by
  have h : depth (scan (univ.erase z).toList) = 2*m-1 := by
    rw [scan_length,length_toList,card_erase_of_mem (mem_univ z),card_univ,size]
  refine ⟨_,h,fun x y hx hy => scan_identifies z x y (hx.trans hy.symm),?_⟩
  rw [h]
  exact fun q => homogeneous_lower q size

end Screening.Observation
