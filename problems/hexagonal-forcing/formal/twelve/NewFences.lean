import TrineStamp
import TrineSteps

/-! Additional pruning for the two ordered zero-defect contacts of a six-cell terminal. Incompatible fence positions cannot both be occupied. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow

def clearFork (R : Triple) : Bool :=
  (fences R.room R.west R.east).all (fun L =>
    (fences R.room R.east R.west).all (fun M =>
      L.any fun p => M.any fun q => skip3 p q))

def usableTripods := tripods.filter clearFork

theorem prune_count : usableTripods.length=14 := by decide +kernel

theorem not_crowded {R : Triple} {P Q : Pt → Prop} (m : R ∈ tripods)
    (l : ∀ L ∈ fences R.room R.west R.east, ∃ p ∈ L, P p)
    (r : ∀ M ∈ fences R.room R.east R.west, ∃ q ∈ M, Q q)
    (d : ∀ p q, P p → Q q → skip3 p q=true) :
    R ∈ usableTripods := by
  refine List.mem_filter.mpr ⟨m,List.all_eq_true.mpr (fun L a =>
    List.all_eq_true.mpr (fun M b => ?_))⟩
  obtain ⟨p,y,f⟩ := l _ a
  obtain ⟨q,z,g⟩ := r _ b
  exact List.any_eq_true.mpr ⟨p,y,List.any_eq_true.mpr ⟨q,z,d p q f g⟩⟩

end Grow

end Hex.Honey
