import SplitPositions

/-! If the remaining half-rate points are all in A, the probability of
two specified successive points in the order restricted to A is a
product of the corresponding rates, each normalised in its own phase. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

def leading (x y : α) (A : Finset α) (o : α → ℕ) :=
  early x (A.erase x) o ∧ early y ((A.erase x).erase y) o

noncomputable def serial (x y : α) (A : Finset α) : Reading α :=
  fun o => hit (leading x y A o)

theorem serial_first (x y : α) (A : Finset α) (xy : x ≠ y) :
    (fun o => serial x y A (front x o)) = first y ((A.erase x).erase y) := by
  have n : x ∉ (A.erase x).erase y := by simp
  funext o
  simp [serial,leading,first,early_here (notMem_erase _ _),early_skip n xy.symm]

theorem local_serial (xa : x ∈ A) (ya : y ∈ A) : Local A (serial x y A) := by
  intro o p h
  unfold serial leading
  rw [early_same h xa (erase_subset _ _),
    early_same h ya (Subset.trans (erase_subset y _) (erase_subset x _))]

theorem serial_formula (ra : R ⊆ A) (inc : A ⊆ S) (xa : x ∈ A) (ya : y ∈ A) (xy : x ≠ y) :
    avg R S (serial x y A) =
      rate R x * (rate (step R x) y / size (step R x) (A.erase x)) / size R A := by
  have n := size_pos R (show A.Nonempty from ⟨x,xa⟩)
  apply (eq_div_iff n.ne').mpr
  rw [mul_comm,project ra inc (local_serial xa ya),average _ _ ⟨x,xa⟩,
    sum_eq_single_of_mem x xa,serial_first _ _ _ xy]
  · have e := mem_erase.mpr ⟨xy.symm,ya⟩
    have a := retain_step ra x
    rw [single a e (erase_subset _ _) (notMem_erase _ _),insert_erase e,
      pool_size,union_eq_right.mpr a,sdiff_eq_empty_iff_subset.mpr a]
    simp
  · intro i m ne
    have u : (fun o => serial x y A (front i o)) = fun _ => (0:ℚ) :=
      funext fun o => hit_no (fun c => early_lost (mem_erase.mpr ⟨ne,m⟩) x o c.1)
    rw [u,constant,mul_zero]

end Screening.Split.Ordering
