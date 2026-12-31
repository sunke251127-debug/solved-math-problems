import FiveClasses
import ForkTableA
import ForkTableB
import ForkTableC
import ForkTableD
import ForkTableE

/-! The two tables with no possible trio are included in the coverage argument. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


namespace World

theorem fork_coverage {Z : Stock} {A : Finset Pt}
    (a : ∀ v ∈ ForkTableA.used, TriJoin Z best3_0 v)
    (b : ∀ v ∈ ForkTableB.used, TriJoin Z best3_1 v)
    (d : ∀ v ∈ ForkTableD.used, TriJoin Z best3_3 v)
    (h : Class12 .fork6 A) : Within Z A := by
  obtain ⟨o,D,rfl,r,g⟩ := h
  obtain ⟨_,_,q,m⟩ := D.fork_size o g
  obtain ⟨L,w,e⟩ := match_six (D.optimal_compact (by decide) o r) q m
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact covered_fork o g e PicksA.identity_code Mid3A.checked PicksA.site
      (ForkTableA.include_all a)
  · exact covered_fork o g e PicksB.identity_code Mid3B.checked PicksB.site
      (ForkTableB.include_all b)
  · exact covered_fork o g e PicksC.identity_code Mid3C.checked PicksC.site
      (ForkTableC.include_all (by simp [ForkTableC.used]))
  · exact covered_fork o g e PicksD.identity_code Mid3D.checked PicksD.site
      (ForkTableD.include_all d)
  exact covered_fork o g e PicksE.identity_code Mid3E.checked PicksE.site
    (ForkTableE.include_all (by simp [ForkTableE.used]))

end World

end Hex.Honey
