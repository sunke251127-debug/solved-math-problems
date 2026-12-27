import Bank8Group0
import Bank8Group1
import Bank8Group2
import Bank8Group3
import Bank8Group4
import Bank8Group5
import Bank8Group6
import Bank8Group7
import Bank8Group8
import Bank8Group9
import Bank8Group10
import Bank8Group11
import Bank8Group12
import Bank8Group13
import Bank8Group14
import Bank8Group15

/-! Each index represents a different optimum. -/
namespace Hex.Honey.Grow

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem bank8_ok : Witnesses bank8 8 80 := by
  constructor
  · rfl
  · exact Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (yes_group8_0) yes_group8_1) yes_group8_2) yes_group8_3) yes_group8_4) yes_group8_5) yes_group8_6) yes_group8_7) yes_group8_8) yes_group8_9) yes_group8_10) yes_group8_11) yes_group8_12) yes_group8_13) yes_group8_14) yes_group8_15
  · decide +kernel

theorem at_least_8 : AtLeast 8 80 := bank8_ok.count

end Hex.Honey.Grow
