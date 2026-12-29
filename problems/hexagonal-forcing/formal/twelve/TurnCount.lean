import MotionCount

/-! The order of the rotation subgroup is determined exactly by the half-turn and the third-turn tests. This is independent of minimality. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

theorem zero_mem (A : Finset Pt) : (0 : I) ∈ angles A false := by
  apply angle_iff.mpr
  refine ⟨⟨0,0,false⟩,rfl,rfl,?_⟩
  change A=A.image (fun p => (0:Pt)+p)
  simp

theorem plus_mem (a : i ∈ angles A false) (b : j ∈ angles A false) :
    i+j ∈ angles A false := by
  obtain ⟨g,c,rfl,e⟩ := angle_iff.mp a
  obtain ⟨h,d,rfl,v⟩ := angle_iff.mp b
  exact angle_iff.mpr ⟨g.afterSpin h,rfl,rfl,Pose.spin_keep c d e v⟩

theorem half_iff : (3 : I) ∈ angles A false ↔ Twofold A := by
  rw [angle_iff]
  constructor
  · rintro ⟨g,c,t,v⟩
    exact ⟨g,⟨c,t⟩,v⟩
  rintro ⟨g,⟨c,t⟩,v⟩
  exact ⟨g,c,t,v⟩

theorem third_iff (a : i=2 ∨ i=4) : i ∈ angles A false ↔ Threefold A := by
  constructor
  · intro v
    obtain ⟨g,c,rfl,e⟩ := angle_iff.mp v
    exact ⟨g,⟨c,a⟩,e⟩
  rintro ⟨g,⟨c,t⟩,e⟩
  have q : g.turn ∈ angles A false := angle_iff.mpr ⟨g,c,rfl,e⟩
  have u := plus_mem q q
  rcases a with rfl|rfl <;> rcases t with h|h <;> rw [h] at q u
  · exact q
  · exact u
  · exact u
  exact q

theorem sixth_iff (a : i=1 ∨ i=5) :
    i ∈ angles A false ↔ Twofold A ∧ Threefold A := by
  constructor
  · intro m
    have n := plus_mem m m
    have h := plus_mem n m
    rcases a with rfl|rfl
    · exact ⟨half_iff.mp h,(third_iff (i:=2) (.inl rfl)).mp n⟩
    exact ⟨half_iff.mp h,(third_iff (i:=4) (.inr rfl)).mp n⟩
  rintro ⟨p,q⟩
  rcases a with rfl|rfl
  · exact plus_mem (half_iff.mpr p) ((third_iff (i:=4) (.inr rfl)).mpr q)
  exact plus_mem (half_iff.mpr p) ((third_iff (i:=2) (.inl rfl)).mpr q)

theorem distinct_rotations (A : Finset Pt) :
    (angles A false).card =
      if Twofold A then (if Threefold A then 6 else 2) else (if Threefold A then 3 else 1) := by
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
  rw [w]
  split_ifs <;> decide

end PointGroup

end Hex.Honey
