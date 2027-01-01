import ObserveScan

namespace Screening.Observation
open Finset
variable {ι V : Type} [DecidableEq ι] {F P : Finset ι} {m : ℕ}

-- Free coordinates can even be read in either polarity inside a mixed test.
theorem joint_lower (q : Query V) {e : (ι → Bool) → V → Bool}
    (dis : Disjoint F P) (size : F.card=2*m)
    (permits : allLegal F P e) (sol : solves q F P m e) :
    2*m-1+P.card ≤ depth q := by
  have b : balanced F m := by unfold balanced; omega
  simpa only [price,size] using price_bound q dis b permits sol

theorem joint_scan (dis : Disjoint F P) (size : F.card=2*m)
    (z : ι) (hz : z ∈ F) :
    ∃ q : Query ι, depth q=2*m-1+P.card ∧ solves q F P m (fun x => x) := by
  let L := (F.erase z ∪ P).toList
  refine ⟨scan L,?_,?_⟩
  · have w := dis.mono_left (erase_subset z F)
    rw [scan_length,length_toList,card_union_of_disjoint w,card_erase_of_mem hz,size]
  intro x y hx hy a
  have s : ∀ i ∈ F.erase z ∪ P, x i=y i :=
    fun i hi => scan_data L x y a i (mem_toList.mpr hi)
  have d := mass_more (F:=F.erase z) (x:=x) (y:=y)
    (fun i hi => s i (mem_union_left _ hi))
  rw [mass_drop hz,d] at hx
  rw [mass_drop hz] at hy
  intro i hi
  rcases mem_union.mp hi with h|h
  · by_cases p : i=z
    · subst i
      cases r : x z <;> cases g : y z <;> simp_all
    exact s i (mem_union_left _ (mem_erase.mpr ⟨p,h⟩))
  exact s i (mem_union_right _ h)

theorem joint_637 (q : Query V) {e : (ι → Bool) → V → Bool}
    (dis : Disjoint F P) (size : F.card=38) (r : P.card=600)
    (permits : allLegal F P e) (sol : solves q F P 19 e) :
    637 ≤ depth q := by
  have d := joint_lower q dis size permits sol
  rw [r] at d
  exact d

theorem refusal_cap (K m u e r : ℕ) (low : m ≤ K)
    (a : K-m ≤ e) (b : e+r ≤ K+u) : r ≤ m+u := by
  omega

theorem fill_cap (K m u r : ℕ) (low : m ≤ K) (a : r ≤ m+u) :
    K-m+r ≤ K+u := by
  omega

end Screening.Observation
