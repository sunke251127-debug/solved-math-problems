import PreserveSeries
import ClassFrequencies

/-! Distinguishing the two directions of a mirror relative to the honeycomb colouring. Orders 1, 2, 3 and 4 are included. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow PointGroup

theorem TwoAxes.small (u : 1≤k) (v : k≤4) : Realized k TwoAxes := by
  rcases show k=1 ∨ k=2 ∨ 3≤k by omega with rfl|rfl|w
  · have a := catalogue1.2.1 [(0,0)] (by simp [bests1])
    exact ⟨_,a,⟨⟨(0,0),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩,
      ⟨(0,0),0,true⟩,rfl,by decide +kernel⟩
  · have a := catalogue2.2.1 best2_0 (by simp [bests2])
    exact ⟨_,a,⟨⟨(8,8),3,false⟩,⟨rfl,rfl⟩,by decide +kernel⟩,
      ⟨(12,0),2,true⟩,rfl,by decide +kernel⟩
  exact (two_axes_optima w).mpr (by omega)

theorem all_axes (hk : 1≤k) (s : Bool) :
    Realized k (AxisSign s) ↔ s=true ∨ (k%8≠7 ∧ k%8≠0) := by
  by_cases m : k≤4
  · obtain ⟨A,a,p⟩ := TwoAxes.small hk m
    exact iff_of_true ⟨A,a,p.both_signs s⟩ (.inr (by omega))
  have h : 3≤k := by omega
  cases s with
  | false =>
    constructor
    · rintro ⟨A,a,p⟩
      exact .inr (preserve_exclusions h a p)
    rintro (e|e)
    · contradiction
    obtain ⟨A,a,_,t⟩ := (even_only_optima h).mpr ⟨by omega,e⟩
    exact ⟨A,a,t⟩
  | true =>
    obtain ⟨A,a,_,t⟩ := (odd_only_optima h).mpr (by omega)
    exact iff_of_true ⟨A,a,t⟩ (.inl rfl)

theorem single_axes (hk : 1≤k) (s : Bool) :
    Realized k (SingleAxis s) ↔ if s then 4≤k else 5≤k ∧ k%8≠7 ∧ k%8≠0 := by
  by_cases p : 3≤k
  · cases s
    · exact even_only_optima p
    exact odd_only_optima p
  have n : ¬Realized k (SingleAxis s) := by
    rintro ⟨A,a,u⟩
    have q := (spectrum hk (r:=1) (b:=true)).mp ⟨A,a,mirror_iff.mpr u.forget⟩
    simp [Allowed] at q
    omega
  exact iff_of_false n (by cases s <;> simp <;> omega)

end Hex.Honey
