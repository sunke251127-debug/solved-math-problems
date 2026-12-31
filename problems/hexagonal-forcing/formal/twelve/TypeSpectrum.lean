import TwinSpectrum
import PairSpectrum
import InitialTypes
import ThreeTypes

/-! Classification of the possible planar symmetry groups at every positive forcing number, including the one- and two-forcing boundary cases. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

open Grow

def Allowed (k r : ℕ) (b : Bool) : Prop :=
  (r=1 ∧ 4≤k) ∨
  (r=2 ∧ ((b=false ∧ 3≤k) ∨ (b=true ∧ 2≤k ∧ PairOrder k))) ∨
  (r=3 ∧ ((b=false ∧ 6≤k ∧ (k%12=3 ∨ k%12=6)) ∨
          (b=true ∧ (k=3 ∨ k%24=6)))) ∨
  (r=6 ∧ b=true ∧ k=1)

variable {r : ℕ}

theorem at_least_three (hk : 3≤k) : Occurs k r b ↔ Allowed k r b := by
  have L : 2≤k := by omega
  have ne : k≠1 := by omega
  by_cases h : r=1 ∨ r=2 ∨ r=3
  · rcases h with rfl|rfl|rfl <;> cases b
    · rw [translate_class (Q:=TrivialStabilizer) (fun _ => bare_iff)]
      simpa [Allowed] using asymmetric_optima hk
    · rw [translate_class (Q:=OnlyMirror) (fun _ => mirror_iff)]
      simpa [Allowed] using mirror_only_optima hk
    · rw [translate_class (Q:=OnlyHalf) (half_only_iff hk)]
      exact iff_of_true (half_only_optima hk) (by simp [Allowed,hk])
    · rw [translate_class (Q:=TwoAxes) (axes_iff hk)]
      simpa [Allowed,L,PairOrder] using two_axes_optima hk
    · rw [translate_class (Q:=OnlyThree) (thirds hk)]
      simpa [Allowed] using only_three_optima hk
    rw [translate_class (Q:=WithAxes) (triple_axes hk)]
    simpa [Allowed] using dihedral_optima hk
  constructor
  · rintro ⟨A,a,p⟩
    exact (h (sizes hk a p)).elim
  intro w
  unfold Allowed at w
  rcases w with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,_,e⟩ <;> omega

theorem spectrum (hk : 1≤k) : Occurs k r b ↔ Allowed k r b := by
  rcases show k=1 ∨ k=2 ∨ 3≤k by omega with rfl|rfl|h
  · have e : Allowed 1 r b ↔ r=6 ∧ b=true := by simp [Allowed,PairOrder]
    rw [e]
    constructor
    · rintro ⟨A,a,p⟩
      exact unique_type p (first_type a)
    rintro ⟨rfl,rfl⟩
    have a := catalogue1.2.1 [(0,0)] (by simp [bests1])
    exact ⟨_,a,first_type a⟩
  · have e : Allowed 2 r b ↔ r=2 ∧ b=true := by simp [Allowed,PairOrder]
    rw [e]
    constructor
    · rintro ⟨A,a,p⟩
      exact unique_type p (second_type a)
    rintro ⟨rfl,rfl⟩
    have a := catalogue2.2.1 best2_0 (by simp [bests2])
    exact ⟨_,a,second_type a⟩
  exact at_least_three h

end PointGroup

end Hex.Honey
