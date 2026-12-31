import TideExample

/-! When negative marks are permitted, a unique scale up to global sign has all three marks between minus three and three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
def tiny : List ℤ := [-3,-2,-1,0,1,2,3]

theorem range_tiny {z : ℤ} (x : -3≤z) (y : z≤3) : z ∈ tiny := by
  simp only [tiny,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem tiny_box :
    ∀ i ∈ tiny, ∀ j ∈ tiny, ∀ l ∈ tiny,
      Test (i,j,l) ↔ (i,j,l)=(3,3,-2) ∨ (i,j,l)=(-3,-3,2) := by decide +kernel

theorem signed_peak {a b c : ℤ} (x : -3≤a) (y : -3≤b) (z : -3≤c)
    (u : a≤3) (v : b≤3) (w : c≤3) :
    Separates (a,b,c) ↔ (a,b,c)=(3,3,-2) ∨ (a,b,c)=(-3,-3,2) := by
  rw [scale_test]
  exact tiny_box a (range_tiny x u) b (range_tiny y v) c (range_tiny z w)

theorem signed_bound {a b c : ℤ} (p : Separates (a,b,c)) :
    3≤max |a| (max |b| |c|) := by
  by_contra! h
  simp only [max_lt_iff,abs_lt] at h
  have g := (signed_peak (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).mp p
  simp only [Prod.mk.injEq] at g
  omega

end Shores.Grading

end Hex.Honey
