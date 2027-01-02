import Shelf38AEnd
import Shelf38BEnd
import SplitThreshold

/-! Order 38 is the first positive order at which all directed sizes together cannot recover the groups of three. The two witnesses even have different numbers of maximum independent sets. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World Hex.Frontier
variable {A B : Finset Pt} {k : ℕ} {R : List Ticket} {r s : Ticket} {D : World} {t : D.Gate}
theorem failure_at_38 : Ambiguous 38 := by
  obtain ⟨D,E,_,_,a,b,g,n⟩ :=
    Shelf38A.cert.compare Shelf38B.cert (by decide +kernel)
  exact ⟨D,E,a,b,g,n⟩

theorem first_failure : IsLeast {k : ℕ | 1≤k ∧ Ambiguous k} 38 :=
  ⟨⟨by decide,failure_at_38⟩,fun _ h => least_possible h.1 h.2⟩

theorem split_witness :
    ¬Congruent Shelf38A.board Shelf38B.board ∧
      (maxima Shelf38B.board).card<(maxima Shelf38A.board).card ∧
      frequency Shelf38A.board 38<frequency Shelf38B.board 38 := by
  have u := Shelf38A.cert
  have v := Shelf38B.cert
  have y : (maxima Shelf38B.board).card<(maxima Shelf38A.board).card := by
    rw [u.2.1,v.2.1];decide
  exact ⟨fun e => y.ne e.max_count,y,by rw [u.2.2.1,v.2.2.1];decide⟩

end Shores.Delta
end Hex.Honey
