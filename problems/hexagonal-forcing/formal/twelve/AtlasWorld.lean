import GableEnd
import Complete6
import WideResult
import FullTwelve
import NineResults
import AtlasTotal

/-! The number of distinct shapes attaining the minimum area for some forcing number from one through twelve. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Atlas

theorem number_twelve : N 12=792236 := by
  have h : CountsClasses (fun A => Optimal A 12) (N 12) := N_complete 12
  exact h.unique OrderTwelve.count

theorem all_shapes : CountsClasses (FirstOrders 12) 3127437 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := N_to_eight
  exact combine a b c d e f g h N_nine Saddle.Gauge.Completion.exact_ten
    N_eleven number_twelve

theorem all_shapes_iff (n : ℕ) : CountsClasses (FirstOrders 12) n ↔ n=3127437 :=
  ⟨fun h => h.unique all_shapes,fun e => e.symm ▸ all_shapes⟩

end Grow.Atlas
end Hex.Honey
