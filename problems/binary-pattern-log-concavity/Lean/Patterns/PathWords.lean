import Patterns.PathBin
import Patterns.WeightedThree

/-! Bridge from the four literal word counts to paths with a distinguished
first edge. The existing unit-weight theorems are unchanged. -/

noncomputable section
namespace Patterns.Weighted.Family
open EdgePath.Law

variable (w : Family)

/-- The exceptional edge is present exactly when the boundary contributes. -/
def pathLaw : EdgePath.Law where
  z := w.z
  c := if w.offset = 0 then w.z else 1
  hz := w.hz
  hzc := by split <;> first | exact le_rfl | exact w.hz'
  hc := by split <;> first | exact le_rfl | exact w.hz'

private theorem path_offset : w.offset=0 ∨ w.offset=1 := by
  unfold offset
  split <;> simp

private theorem shift_boundary : w.model.boundary = (w.offset:ℝ) := by
  simp only [model,offset]
  split <;> simp

private theorem at_zero (ho : w.offset=0) :
    w.pathLaw.c=w.z ∧ w.model.boundary=0 := by
  simp [pathLaw,w.shift_boundary,ho]

private theorem at_one (ho : w.offset=1) :
    w.pathLaw.c=1 ∧ w.model.boundary=1 := by
  simp [pathLaw,w.shift_boundary,ho]

private theorem value_succ (j : ℕ) (f : ℕ → ℝ) :
    w.pathLaw.value (j+2+w.offset) f =
    w.pathLaw.value (j+1+w.offset) (fun i => f (i+1)) +
      w.z * w.pathLaw.value (j+w.offset) (fun i => f (i+1)) := by
  rcases w.path_offset with ho|ho
  · rw [ho]
    cases j with
    | zero =>
      simp [value_two,value_one,value_zero,(w.at_zero ho).1]
    | succ i => exact w.pathLaw.value_step i f
  · rw [ho]
    exact w.pathLaw.value_step j f

private theorem path_row (n s r a : ℕ) :
    row w.model 1 s n r (a+w.offset) =
      w.pathLaw.value (r+w.offset) (fun i => shifted n s (a+i)) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 =>
      rcases w.path_offset with ho|ho
      · rw [ho]; simp [row,value_zero]
      · rw [ho]; simp [row,value_one]
    | 1 =>
      rcases w.path_offset with ho|ho
      · rw [ho]; simp [row,value_one,(w.at_zero ho).2]
      · rw [ho]; simp [row,value_two,(w.at_one ho).1,(w.at_one ho).2]
    | j+2 =>
      rw [row, value_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.add_zero, show a+w.offset+1=a+1+w.offset by omega,
        ih (j+1) (by omega), ih j (by omega), show w.model.z=w.z by rfl]
      simp only [Nat.add_assoc, Nat.add_comm 1]

private theorem path_mass (hp : w.a+w.b=1) (r : ℕ) :
    mass w.model r = w.pathLaw.total (r+w.offset) := by
  have hp' : w.model.p = 1 := by
    change (w.a:ℝ)+w.b=1
    exact_mod_cast hp
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      rcases w.path_offset with ho|ho <;> simp [ho,mass]
    | 1 =>
      rcases w.path_offset with ho|ho
      · simp [mass,hp',ho,(w.at_zero ho).2]
      · simp [mass,hp',ho,(w.at_one ho).1,(w.at_one ho).2]
    | j+2 =>
      rw [mass, hp', one_mul, ih (j+1) (by omega), ih j (by omega)]
      exact (w.value_succ j (fun _ => 1)).symm

theorem weighted_path_count (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n)
    (hs : 1 ≤ k+w.model.degreeShift ∨ w.index k ≤ n) :
    w.words n k = w.pathLaw.entry n (w.index k) (k+w.model.degreeShift) := by
  rw [words_eq_entry w n k hn, entry, hp]
  have hv := w.path_row n (k+w.model.degreeShift) (k+w.model.rowShift) 0
  simp only [zero_add] at hv
  rw [hv]
  unfold EdgePath.Law.entry value index
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases h : i ≤ n
  · simp [shifted, test, h]
  · unfold index at hs
    simp [shifted,test,h,Nat.choose_eq_zero_of_lt (show n-i < k+w.model.degreeShift by omega)]

theorem weighted_path_gamma (hp : w.a+w.b=1) (k : ℕ) (hk : 1 ≤ k) :
    gamma w.model k = 1+((k:ℝ)+w.model.degreeShift)*
      (w.pathLaw.total (w.index k)^2 -
        w.pathLaw.total (w.index k-1)*w.pathLaw.total (w.index k+1))/
        w.pathLaw.total (w.index k)^2 := by
  rw [gamma, det_eq _ k hk, w.path_mass hp, w.path_mass hp, w.path_mass hp]
  unfold index
  rw [show k-1+w.model.rowShift+w.offset=k+w.model.rowShift+w.offset-1 by omega,
    show k+1+w.model.rowShift+w.offset=k+w.model.rowShift+w.offset+1 by omega]

end Patterns.Weighted.Family
