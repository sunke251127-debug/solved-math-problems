import ZeroAdd

/-! Frequencies under either congruence convention follow from the six independently certified rosters. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup Shores


theorem SixBooks.counts {U₁ U₂ U₃ U₄ U₅ U₆ : Stock}
    (six_rosters : SixBooks U₁ U₂ U₃ U₄ U₅ U₆) :
    CountsClasses MinimalTen 177638 ∧
    CountsClasses (fun A => MinimalTen A ∧ Asymmetric A) 176769 ∧
    CountsClasses (fun A => MinimalTen A ∧ Twofold A) 664 ∧
    CountsClasses (fun A => MinimalTen A ∧ AxisSign false A) 0 ∧
    CountsClasses (fun A => MinimalTen A ∧ AxisSign true A) 205 ∧
    DirectCount MinimalTen 355071 := by
  refine ⟨six_rosters.all,?_,?_,?_,?_,six_rosters.hands⟩
  · apply (six_rosters.complement .nontrivial).rewrite
    intro A
    exact and_congr_right fun h => (not_congr (symmetry_ten h.1)).trans not_not
  · apply (six_rosters.test .half).rewrite
    exact fun _ => and_congr_right (fun _ => Test.half_iff)
  · apply (six_rosters.test .keep).rewrite
    exact fun _ => and_congr_right (fun _ => Test.keep_iff)
  apply (six_rosters.test .swap).rewrite
  exact fun _ => and_congr_right (fun _ => Test.swap_iff)

end Grow.Saddle.Gauge

end Hex.Honey
