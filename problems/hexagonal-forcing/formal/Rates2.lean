import MenuBills
import Menu2A

/-! Universal one- and two-gate histograms on the thirteen-cell clip. -/
namespace Hex.Honey.Charge
open Menu2A

def hubEnd := billsOf tags ((0 : Fin 8),true) (0,true)
def hubMiddle := billsOf tags ((0 : Fin 8),true) (6,false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem hub_rates : regularBills tags posts hubEnd hubMiddle := by
  unfold regularBills
  simp only [posts,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Hex.Honey.Charge
