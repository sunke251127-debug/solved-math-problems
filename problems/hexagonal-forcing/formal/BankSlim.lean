import BankSlimGroup0
import BankSlimGroup1
import BankSlimGroup2
import BankSlimGroup3
import BankSlimGroup4
import BankSlimGroup5
import BankSlimGroup6
import BankSlimGroup7
import BankSlimGroup8
import BankSlimGroup9
import BankSlimGroup10
import BankSlimGroup11
import BankSlimGroup12
import BankSlimGroup13
import BankSlimGroup14
import BankSlimGroup15

/-! Each index represents a different optimum. -/
namespace Hex.Honey.Grow

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem bankSlim_ok : Witnesses bankSlim 6 125 := by
  constructor
  · rfl
  · exact Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (yes_groupSlim_0) yes_groupSlim_1) yes_groupSlim_2) yes_groupSlim_3) yes_groupSlim_4) yes_groupSlim_5) yes_groupSlim_6) yes_groupSlim_7) yes_groupSlim_8) yes_groupSlim_9) yes_groupSlim_10) yes_groupSlim_11) yes_groupSlim_12) yes_groupSlim_13) yes_groupSlim_14) yes_groupSlim_15
  · decide +kernel

theorem at_least_Slim : AtLeast 6 125 := bankSlim_ok.count

end Hex.Honey.Grow
