import TideLow
import TideMiddle
import TideHigh
import TideSigned
import TidePower
import TidePeak

/-! Allowing arbitrarily large signed coefficients cannot give a smaller absolute increment for the three-bucket statistic. -/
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

theorem step_ge (p : Separates (a,b,c)) (h : 0<pitch (a,b,c)) :
    20≤pitch (a,b,c) := by
  let t := 3*a+b+c
  have e : pitch (a,b,c)=2*t := by simp only [t,pitch,dot]; omega
  by_contra! v
  apply avoids p e (by omega)
  have m : t.toNat=1 ∨ t.toNat=2 ∨ t.toNat=3 ∨ t.toNat=4 ∨ t.toNat=5 ∨ t.toNat=6 ∨ t.toNat=7 ∨ t.toNat=8 ∨ t.toNat=9 := by omega
  rcases m with h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h1];exact no_step1
  · rw [h2];exact no_step2
  · rw [h3];exact no_step3
  · rw [h4];exact no_step4
  · rw [h5];exact no_step5
  · rw [h6];exact no_step6
  · rw [h7];exact no_step7
  · rw [h8];exact no_step8
  · rw [h9];exact no_step9

theorem absolute (p : Separates (a,b,c)) : 20≤|pitch (a,b,c)| := by
  rcases lt_or_gt_of_ne (complete p).1 with l|l
  · have e := step_ge (reverse_scale p)
    have y : pitch (-a,-b,-c)= -pitch (a,b,c) := by
      simp only [pitch,dot,neg_mul]
      omega
    rw [y] at e
    rw [abs_of_neg l]
    exact e (by omega)
  rw [abs_of_pos l]
  exact step_ge p l

end Shores.Grading

end Hex.Honey
