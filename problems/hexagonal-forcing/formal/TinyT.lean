import SpectrumNumber
import FirstFailure

/-! At four the three joint optima give exactly two histograms.
The remaining established small cases have one. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}

open Grow

theorem T_of_unique {S : Stock} (p : 1≤k) (u : JointCatalogue S k 1) :
    T k=1 := by
  apply T_single p
  intro A B a b
  obtain ⟨i,x,_⟩ := (u.2.2 A).mp a
  obtain ⟨j,y,_⟩ := (u.2.2 B).mp b
  have h := u.1
  have e : i=j := Fin.ext (by omega)
  subst i
  exact funext (y.symm.trans x).frequencies

set_option maxHeartbeats 1000000 in
theorem four_spectra : jointSpectra 4={frequency best4_0.toFinset,frequency best4_3.toFinset} := by
  ext f
  constructor
  · rintro ⟨A,a,rfl⟩
    obtain ⟨i,x,_⟩ := (double4.2.2.2 A).mp a
    have e := funext x.frequencies
    rw [e,Set.mem_insert_iff,Set.mem_singleton_iff]
    have l : jointBests4.length=3 := rfl
    rcases (show i=⟨0,by omega⟩ ∨ i=⟨1,by omega⟩ ∨ i=⟨2,by omega⟩ by
      simp only [Fin.ext_iff];omega) with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inl (funext twin_pair.2.2.2).symm
    exact .inr rfl
  rintro (h|h)
  · exact ⟨_,twin_pair.1,h.symm⟩
  exact ⟨_,double4.2.2.1 _ (List.get_mem jointBests4 ⟨2,by decide⟩),
    (Set.mem_singleton_iff.mp h).symm⟩

set_option maxHeartbeats 1000000 in
theorem T_initial : T 1=1 ∧ T 2=1 ∧ T 3=1 ∧ T 4=2 ∧ T 5=1 := by
  refine ⟨T_of_unique (by decide) joint1,T_of_unique (by decide) double2.2,
    T_of_unique (by decide) double3.2,?_,?_⟩
  · rw [T,four_spectra]
    apply Set.ncard_pair
    intro e
    have z := congrFun e 4
    rw [best4_0_checked.bins,best4_3_checked.bins] at z
    revert z
    decide +kernel
  apply T_single (by decide)
  intro A B a b
  have v := rigid_part (Or.inl rfl) a.1 b.1
  exact funext (v.2.mp (v.1.mp (a.2.trans b.2.symm)))

end Hex.Honey
