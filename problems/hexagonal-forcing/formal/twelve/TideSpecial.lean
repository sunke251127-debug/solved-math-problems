import TideTen

/-! All signed integer triples attaining increment twenty. Only the reduction of the first two entries modulo ten matters. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}

variable {a b c : ℤ}

theorem test_twenty (e : pitch (a,b,c)=20) :
    Test (a,b,c) ↔ Test (residue 10 (a%20) (b%20)) := by
  refine ⟨fun h => lowered (sound h) e,?_⟩
  intro h
  refine ⟨by omega,?_⟩
  have g : symbol (a,b,c)=symbol (residue 10 (a%20) (b%20)) := by
    funext m
    rw [symbol,symbol,residue_pitch,e]
    have w : c=10-3*a-b := by simp only [pitch,dot] at e; omega
    let z := a/20*((base m).1-3*(base m).2.2) +
             b/20*((base m).2.1-(base m).2.2)
    have y : origin (a,b,c) m=
        origin (residue 10 (a%20) (b%20)) m+z*20 := by
      simp only [origin,dot,residue,z,Int.emod_def,w]
      ring
    rw [y,Int.add_mul_emod_self_right]
    rfl
  rw [g]
  exact h.2

theorem least_all (e : pitch (a,b,c)=20) :
    Separates (a,b,c) ↔ a%2=1 ∧ a%5≠0 ∧ b%10=a%10 := by
  have v (x : ℤ) : (x%20).toNat ∈ List.range 20 := by rw [List.mem_range]; omega
  have h := special_box _ (v a) _ (v b)
  rw [scale_test,test_twenty e]
  simp only [special,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (20:ℤ)≠0))] at h
  rw [h]
  omega

end Shores.Grading

end Hex.Honey
