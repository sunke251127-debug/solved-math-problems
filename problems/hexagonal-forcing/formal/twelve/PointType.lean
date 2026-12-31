import TurnCount
import RangeClasses

/-! A planar symmetry type records the order of the rotation subgroup and whether a reflection exists. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

def Has (A : Finset Pt) (r : ℕ) (b : Bool) :=
  (angles A false).card=r ∧ (ParityMotion true A A ↔ b=true)

def Occurs (k r : ℕ) (b : Bool) := Realized k (fun A => Has A r b)

theorem counts {r : ℕ} (p : Has A r b) :
    (angles A false).card=r ∧ (angles A true).card=if b then r else 0 := by
  refine ⟨p.1,?_⟩
  cases b with
  | false =>
    have q : ¬(angles A true).Nonempty := fun m => Bool.false_ne_true (p.2.mp (exists_iff.mp m))
    rw [not_nonempty_iff_eq_empty.mp q]
    rfl
  | true => exact (mate_card (p.2.mpr rfl)).trans p.1

theorem bare_iff : Has A 1 false ↔ TrivialStabilizer A := by
  unfold Has TrivialStabilizer Unturned
  rw [distinct_rotations]
  by_cases t : Twofold A <;> by_cases s : Threefold A <;> simp [t,s]

theorem mirror_iff : Has A 1 true ↔ OnlyMirror A := by
  unfold Has OnlyMirror Unturned
  rw [distinct_rotations]
  by_cases t : Twofold A <;> by_cases s : Threefold A <;> simp [t,s]

theorem half_only_iff (hk : 3≤k) (a : Optimal A k) : Has A 2 false ↔ OnlyHalf A := by
  have n : Twofold A → ¬Threefold A := by
    rintro ⟨g,⟨u,v⟩,e⟩ y
    exact threefold_no_half hk a y u v e
  unfold Has OnlyHalf
  rw [distinct_rotations]
  by_cases t : Twofold A
  · simp [t,n t]
  by_cases s : Threefold A <;> simp [t,s]

theorem axes_iff (hk : 3≤k) (a : Optimal A k) : Has A 2 true ↔ TwoAxes A := by
  have n : Twofold A → ¬Threefold A := by
    rintro ⟨g,⟨u,v⟩,e⟩ y
    exact threefold_no_half hk a y u v e
  unfold Has TwoAxes
  rw [distinct_rotations]
  by_cases t : Twofold A
  · simp [t,n t]
  by_cases s : Threefold A <;> simp [t,s]

theorem unique_type {r s : ℕ} {c : Bool} (u : Has A r b) (v : Has A s c) : r=s ∧ b=c := by
  have t := u.2.symm.trans v.2
  exact ⟨u.1.symm.trans v.1,by cases b <;> cases c <;> simp_all⟩

end PointGroup

end Hex.Honey
