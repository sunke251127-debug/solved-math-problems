import SpectrumNumber
import Position

/-! Exact number of distinct joint spectra at multiples of four. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}


theorem joint_range (p : 0<n) :
    jointSpectra (4*n+4)=(↑((range (n/2+1)).image (pattern n)) : Set (ℕ → ℕ)) := by
  ext f
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨A,w,rfl⟩
    obtain ⟨j,⟨h,e⟩,_⟩ := extra_spectrum p w
    exact ⟨j,mem_range.mpr (by omega),e.symm⟩
  rintro ⟨j,h,rfl⟩
  exact example_at p (Nat.le_of_lt_succ (mem_range.mp h))

theorem T_extra (p : 0<n) : T (4*n+4)=n/2+1 := by
  rw [T,joint_range p,Set.ncard_coe_finset,card_image_of_injOn,card_range]
  intro i u j v e
  exact pattern_inj p (Nat.le_of_lt_succ (mem_range.mp u))
    (Nat.le_of_lt_succ (mem_range.mp v)) e

theorem extra_signature (p : 0<n) :
    {t : ℕ | ∃ A, JointOptimal A (4*n+4) ∧ frequency A (4*n+4)=t} =
    (↑((range (n/2+1)).image (Charge.low n)) : Set ℕ) := by
  ext t
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨A,a,rfl⟩
    obtain ⟨j,⟨h,e⟩,_⟩ := extra_spectrum p a
    exact ⟨j,mem_range.mpr (by omega),((congrFun e _).trans (low_at p h)).symm⟩
  rintro ⟨j,h,rfl⟩
  have u := Nat.le_of_lt_succ (mem_range.mp h)
  obtain ⟨A,a,e⟩ := example_at p u
  exact ⟨A,a,(congrFun e _).trans (low_at p u)⟩

theorem extra_sixteen :
    {t : ℕ | ∃ A, JointOptimal A 16 ∧ frequency A 16=t}={1354880,1346816} := by
  rw [extra_signature (n:=3) (by decide)]
  rw [show (range (3/2+1)).image (Charge.low 3)=({1354880,1346816} : Finset ℕ)
    by decide +kernel]
  simp

theorem extra_twenty :
    {t : ℕ | ∃ A, JointOptimal A 20 ∧ frequency A 20=t}={48165888,47879168,47875584} := by
  rw [extra_signature (n:=4) (by decide)]
  rw [show (range (4/2+1)).image (Charge.low 4)=({48165888,47879168,47875584} : Finset ℕ)
    by decide +kernel]
  simp

end Hex.Honey
