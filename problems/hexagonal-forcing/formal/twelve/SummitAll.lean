import SummitMore
import SummitTen
import ZeroFinal
import DuoResult

/-! Combine eight full catalogues. The remaining total is a difference of actual orbit counts. No exact numerical value of N 10 is assumed. -/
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

theorem eight_complete :
    CountsClasses EightTrees 252025 ∧
    CountsClasses (fun A => EightTrees A ∧ Asymmetric A) 250513 ∧
    DirectCount EightTrees 503526 :=
  eight_counts six_rosters SignedList.count ShoreTree30.verified

theorem total_ten :
    252049≤Grow.N 10 ∧
    CountsClasses OtherTrees (Grow.N 10-252025) ∧
    CountsClasses (fun A => Optimal A 10 ∧ Asymmetric A) (Grow.N 10-1512) ∧
    DirectCount (fun A => Optimal A 10) (2*Grow.N 10-524) :=
  ⟨new_lower eight_complete.1,(rest_counts eight_complete.1).2,
    all_counts eight_complete.1 eight_complete.2.1 eight_complete.2.2⟩

end Grow.Saddle.Gauge

end Hex.Honey
