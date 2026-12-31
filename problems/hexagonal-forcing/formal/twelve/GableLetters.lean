import GableLinks
import GableSeed5
import GableSeed14
import GableSeed22
import ShortFork

/-! The three small branches. Each proof works in both charts of the port. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Gable
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {k c m v : ℕ}
  {N : List ℕ} {K : Ledger} {s : Strip} {A : Finset Pt} {Z : Stock}

theorem rear (a : Optimal D.A 10) (sr : state D r=(1,1,0,2,2))
    (cr : t ∈ D.joint r) (num : D.numRegion t=3) :
    D.Drawn t r (D.branchBody r t) gableCore5 := by
  have b : D.SmallCrown r t 10 := ⟨by decide,a,((state_iff a).mp sr).2.2.2.1,cr,num⟩
  intro G g
  refine ⟨gableCore5x0,by decide +kernel,?_⟩
  rw [b.rear g,show rearThree.toFinset=gableCore5x0.toFinset by decide +kernel]

theorem four (a : Optimal D.A 10) (sr : state D r=(6,1,0,4,2))
    (cr : t ∈ D.joint r) : D.Drawn t r (D.branchBody r t) gableCore14 := by
  obtain ⟨_,w,_,q,d⟩ := (state_iff a).mp sr
  have z : D.tag r=4 := by simp [World.tag,q,d]
  rw [show gableCore14=branch4 from rfl]
  exact D.four_branch (by decide) a (lone w cr) z

theorem six (a : Optimal D.A 10) (sr : state D r=(10,1,0,6,0))
    (cr : t ∈ D.joint r) : D.Drawn t r (D.branchBody r t) gableCore22 := by
  obtain ⟨_,w,_,q,_⟩ := (state_iff a).mp sr
  rw [show gableCore22=branch6 from rfl]
  exact six_leaf D (by decide) a (lone w cr) q

theorem unequal (h : D.numRegion t=3) (x : D.JoinAt i j u) : u≠t := by
  intro e
  rw [← e,x.count] at h
  contradiction

end Books.Gable
end Hex.Honey
