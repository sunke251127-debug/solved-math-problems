import PointType
import SignCarrier
import MirrorMove

/-! After choosing a reference mirror the complete set of reversing angles follows from the rotation group. These sets are intrinsic under a change of frame. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def directSet (r : ℕ) : Finset I :=
  if r=1 then {0} else if r=2 then {0,3} else if r=3 then {0,2,4} else univ

def reverseSet (r : ℕ) (a : I) : Finset I := (directSet r).image (fun i => a-i)

theorem direct_angles (u : (angles A false).card=r) : angles A false=directSet r := by
  have w : angles A false =
      if Twofold A then (if Threefold A then univ else {0,3}) else
        (if Threefold A then {0,2,4} else {0}) := by
    ext i
    have t : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide
    have a := third_iff (A:=A) (i:=2) (.inl rfl)
    have b := third_iff (A:=A) (i:=4) (.inr rfl)
    have c := sixth_iff (A:=A) (i:=1) (.inl rfl)
    have d := sixth_iff (A:=A) (i:=5) (.inr rfl)
    by_cases p : Twofold A <;> by_cases q : Threefold A <;>
      rcases t i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [zero_mem,a,b,c,d,half_iff,p,q,if_true,if_false] <;> decide
  rw [← u,distinct_rotations,w]
  split_ifs <;> rfl

theorem possible_counts (u : (angles A false).card=r) : r=1 ∨ r=2 ∨ r=3 ∨ r=6 := by
  rw [← u,distinct_rotations]
  split_ifs <;> decide

theorem is_half_size (u : (angles A false).card=r) : Twofold A ↔ r=2 ∨ r=6 := by
  rw [← u,distinct_rotations]
  by_cases t : Twofold A <;> by_cases z : Threefold A <;> simp [t,z]

theorem is_third_size (u : (angles A false).card=r) : Threefold A ↔ r=3 ∨ r=6 := by
  rw [← u,distinct_rotations]
  by_cases t : Twofold A <;> by_cases z : Threefold A <;> simp [t,z]

theorem subtract_angle (m : i ∈ angles A true) (h : j ∈ angles A b) :
    i-j ∈ angles A (!b) := by
  obtain ⟨g,t,rfl,v⟩ := angle_iff.mp m
  obtain ⟨f,u,rfl,w⟩ := angle_iff.mp h
  apply angle_iff.mpr
  refine ⟨timesReversing g f,congrArg Bool.not u,rfl,?_⟩
  rw [times_map t,← image_image,← w,← v]

theorem reverse_angles (u : (angles A false).card=r) (m : i ∈ angles A true) :
    angles A true=reverseSet r i := by
  unfold reverseSet
  rw [← direct_angles u]
  apply Finset.ext
  intro t
  constructor
  · intro h
    exact mem_image.mpr ⟨_,subtract_angle m h,(by decide : ∀ x y : I, x-(x-y)=y) i t⟩
  intro h
  obtain ⟨j,v,rfl⟩ := mem_image.mp h
  exact subtract_angle m v

theorem no_reversing (u : Has A r false) : angles A true=∅ :=
  card_eq_zero.mp (by simpa using (counts u).2)

theorem transfer (v : Congruent A B) (u : Has A r b) : Has B r b := by
  have t : Twofold B ↔ Twofold A := ⟨v.symm.take_half,v.take_half⟩
  have z : Threefold B ↔ Threefold A := ⟨v.symm.take_third,v.take_third⟩
  refine ⟨?_,Iff.trans ⟨v.symm.take_mirror,v.take_mirror⟩ u.2⟩
  rw [← u.1,distinct_rotations,distinct_rotations,t,z]

end PointGroup

end Hex.Honey
