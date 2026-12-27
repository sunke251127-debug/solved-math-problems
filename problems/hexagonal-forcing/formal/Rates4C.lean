import Rates4A
import Menu4C

/-! Universal one- and two-gate histograms on the second 31-cell clip. -/
namespace Hex.Honey.Charge
open Menu4C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem eight_rates_C : regularBills tags posts eightEnd eightMiddle := by
  unfold regularBills
  simp only [posts,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Hex.Honey.Charge
