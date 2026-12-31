import AtlasUnion

/-! Combine separately verified counts without inspecting any archive of coordinates. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Atlas

theorem combine
    (h1 : N 1=1)
    (h2 : N 2=1)
    (h3 : N 3=4)
    (h4 : N 4=8)
    (h5 : N 5=232)
    (h6 : N 6=4309)
    (h7 : N 7=167)
    (h8 : N 8=2101)
    (h9 : N 9=82017)
    (h10 : N 10=2210800)
    (h11 : N 11=35561)
    (h12 : N 12=792236) :
    CountsClasses (FirstOrders 12) 3127437 := by
  have q := through 12
  have a : (∑ j ∈ range 12, N (j+1))=3127437 := by
    simp only [show 12=Nat.succ 11 by rfl,sum_range_succ,sum_range_zero]
    change 0+N 1+N 2+N 3+N 4+N 5+N 6+N 7+N 8+N 9+N 10+N 11+N 12=3127437
    rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  rw [a] at q
  exact q

end Grow.Atlas
end Hex.Honey
