import SummitTotal
import ShoreTree4
import ShoreTree6
import ShoreTree30

/-! Exact distribution over every symmetric order-ten optimum. Each of the three finite catalogues includes its own reconstruction and separation proof. -/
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

open Books Census16 PointGroup

theorem rosters_ten :
    ThreeTallies ShoreTree4.family ShoreTree6.family ShoreTree30.family :=
  ⟨ShoreTree4.verified,ShoreTree6.verified,ShoreTree30.verified⟩

theorem symmetry_counts_ten :
    CountsClasses (fun A => Optimal A 10 ∧ ¬Asymmetric A) 1512 ∧
    CountsClasses (fun A => Optimal A 10 ∧ Twofold A) 988 ∧
    CountsClasses (fun A => Optimal A 10 ∧ ParityMotion true A A) 524 ∧
    CountsClasses (fun A => Optimal A 10 ∧ AxisSign false A) 47 ∧
    CountsClasses (fun A => Optimal A 10 ∧ AxisSign true A) 477 ∧
    DirectCount (fun A => Optimal A 10 ∧ ¬Asymmetric A) 2500 :=
  ⟨rosters_ten.all,rosters_ten.half,rosters_ten.mirrors,rosters_ten.preserve,
    rosters_ten.exchange,rosters_ten.direct⟩

end Grow.Saddle.Gauge

end Hex.Honey
