import PointType
import RotatingOnly

/-! All possible rotation orders for an extremal system with forcing number at least three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

theorem third_size (hk : 3≤k) (a : Optimal A k) :
    (angles A false).card=3 ↔ Threefold A := by
  have n : Twofold A → ¬Threefold A := by
    rintro ⟨g,⟨u,v⟩,e⟩ y
    exact threefold_no_half hk a y u v e
  rw [distinct_rotations]
  by_cases t : Twofold A
  · simp [t,n t]
  by_cases s : Threefold A <;> simp [t,s]

theorem sizes (hk : 3≤k) (a : Optimal A k) {r : ℕ} (p : Has A r b) :
    r=1 ∨ r=2 ∨ r=3 := by
  have n : Twofold A → ¬Threefold A := by
    rintro ⟨g,⟨u,v⟩,e⟩ y
    exact threefold_no_half hk a y u v e
  rw [← p.1,distinct_rotations]
  by_cases t : Twofold A
  · rw [if_pos t,if_neg (n t)]
    exact .inr (.inl rfl)
  rw [if_neg t]
  split <;> decide

theorem thirds (hk : 3≤k) (a : Optimal A k) : Has A 3 false ↔ OnlyThree A := by
  simp [Has,OnlyThree,third_size hk a]

theorem triple_axes (hk : 3≤k) (a : Optimal A k) : Has A 3 true ↔ WithAxes A := by
  simp [Has,WithAxes,third_size hk a]

theorem translate_class {r : ℕ} {Q : Finset Pt → Prop}
    (h : ∀ {A}, Optimal A k → (Has A r b ↔ Q A)) :
    Occurs k r b ↔ ∃ A, Optimal A k ∧ Q A := by
  constructor
  · rintro ⟨A,a,c⟩
    exact ⟨A,a,(h a).mp c⟩
  rintro ⟨A,a,c⟩
  exact ⟨A,a,(h a).mpr c⟩

end PointGroup

end Hex.Honey
