import MenuBills
import Menu3A

/-! Universal one- and two-gate histograms on the twenty-two-cell clip. -/
namespace Hex.Honey.Charge
open Menu3A

def sixEnd := billsOf tags ((0 : Fin 13),true) (0,true)
def sixMiddle := billsOf tags ((0 : Fin 13),true) (10,false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem six_rates : regularBills tags posts sixEnd sixMiddle := by
  unfold regularBills
  simp only [posts,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Hex.Honey.Charge
