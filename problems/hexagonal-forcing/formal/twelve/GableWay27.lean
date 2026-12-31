import GableCase27
import AllInnerA
import AllInnerB
import AllInnerC
import AllInnerD
import AllInnerE

/-! Apply the five verified inner catalogues to row 27. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Gable
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {k c m v : ℕ}
  {N : List ℕ} {K : Ledger} {s : Strip} {A : Finset Pt} {Z : Stock}

set_option maxRecDepth 36000
set_option maxHeartbeats 29000000

theorem covers27 (g : Grow.Gable.Approved Z)
    (m : ∀ R ∈ tripods, Grow.Gable.Here Z gableRight27 gableCore5 R)
    (A : Finset Pt) (h : OfTree 27 A) : Within Z A := by
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact neutral27 (D:=D) innerA_cover innerB_cover innerC_cover innerD_cover innerE_cover h g m

end Books.Gable
end Hex.Honey
