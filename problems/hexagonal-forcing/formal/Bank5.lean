import Bank5Group0
import Bank5Group1
import Bank5Group2
import Bank5Group3
import Bank5Group4
import Bank5Group5
import Bank5Group6
import Bank5Group7
import Bank5Group8
import Bank5Group9
import Bank5Group10
import Bank5Group11
import Bank5Group12
import Bank5Group13
import Bank5Group14
import Bank5Group15
import Bank5Group16
import Bank5Group17
import Bank5Group18
import Bank5Group19
import Bank5Group20
import Bank5Group21
import Bank5Group22
import Bank5Group23

/-! Each index represents a different optimum. -/
namespace Hex.Honey.Grow

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem bank5_ok : Witnesses bank5 5 232 := by
  constructor
  · rfl
  · exact Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (yes_group5_0) yes_group5_1) yes_group5_2) yes_group5_3) yes_group5_4) yes_group5_5) yes_group5_6) yes_group5_7) yes_group5_8) yes_group5_9) yes_group5_10) yes_group5_11) yes_group5_12) yes_group5_13) yes_group5_14) yes_group5_15) yes_group5_16) yes_group5_17) yes_group5_18) yes_group5_19) yes_group5_20) yes_group5_21) yes_group5_22) yes_group5_23
  · decide +kernel

theorem at_least_5 : AtLeast 5 232 := bank5_ok.count

end Hex.Honey.Grow
