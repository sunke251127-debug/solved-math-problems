import Bank7Group0
import Bank7Group1
import Bank7Group2
import Bank7Group3
import Bank7Group4
import Bank7Group5
import Bank7Group6
import Bank7Group7
import Bank7Group8
import Bank7Group9
import Bank7Group10
import Bank7Group11
import Bank7Group12
import Bank7Group13
import Bank7Group14
import Bank7Group15
import Bank7Group16
import Bank7Group17
import Bank7Group18
import Bank7Group19
import Bank7Group20

/-! Each index represents a different optimum. -/
namespace Hex.Honey.Grow

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem bank7_ok : Witnesses bank7 7 167 := by
  constructor
  · rfl
  · exact Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (yes_group7_0) yes_group7_1) yes_group7_2) yes_group7_3) yes_group7_4) yes_group7_5) yes_group7_6) yes_group7_7) yes_group7_8) yes_group7_9) yes_group7_10) yes_group7_11) yes_group7_12) yes_group7_13) yes_group7_14) yes_group7_15) yes_group7_16) yes_group7_17) yes_group7_18) yes_group7_19) yes_group7_20
  · decide +kernel

theorem at_least_7 : AtLeast 7 167 := bank7_ok.count

end Hex.Honey.Grow
