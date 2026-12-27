import MenuBills
import Menu4A

/-! Universal one- and two-gate histograms on the first 31-cell clip. -/
namespace Hex.Honey.Charge
open Menu4A

def eightEnd := billsOf tags ((0 : Fin 15),true) (0,true)
def eightMiddle := billsOf tags ((0 : Fin 15),true) (11,false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem eight_rates_A : regularBills tags posts eightEnd eightMiddle := by
  unfold regularBills
  simp only [posts,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Hex.Honey.Charge
