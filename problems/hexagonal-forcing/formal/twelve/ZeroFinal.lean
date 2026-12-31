import ZeroCensus
import ShoreTree1
import ShoreTree2
import ShoreTree3
import ShoreTree4
import ShoreTree5
import ShoreTree6

/-! All three-region order-ten optima, up to congruence or up to direct congruence, with the exact lattice stabilizer frequencies. -/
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


theorem six_rosters :
    SixBooks ShoreTree1.family ShoreTree2.family ShoreTree3.family
      ShoreTree4.family ShoreTree5.family ShoreTree6.family :=
  ⟨ShoreTree1.verified,ShoreTree2.verified,ShoreTree3.verified,
    ShoreTree4.verified,ShoreTree5.verified,ShoreTree6.verified⟩

theorem zero_defect_ten :
    CountsClasses MinimalTen 177638 ∧
    CountsClasses (fun A => MinimalTen A ∧ Asymmetric A) 176769 ∧
    CountsClasses (fun A => MinimalTen A ∧ Twofold A) 664 ∧
    CountsClasses (fun A => MinimalTen A ∧ AxisSign false A) 0 ∧
    CountsClasses (fun A => MinimalTen A ∧ AxisSign true A) 205 ∧
    DirectCount MinimalTen 355071 :=
  six_rosters.counts

end Grow.Saddle.Gauge

end Hex.Honey
