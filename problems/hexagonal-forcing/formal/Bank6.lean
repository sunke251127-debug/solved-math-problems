import Bank6Group0
import Bank6Group1
import Bank6Group2
import Bank6Group3
import Bank6Group4
import Bank6Group5
import Bank6Group6
import Bank6Group7
import Bank6Group8
import Bank6Group9
import Bank6Group10
import Bank6Group11
import Bank6Group12
import Bank6Group13
import Bank6Group14
import Bank6Group15

/-! Each index represents a different optimum. -/
namespace Hex.Honey.Grow

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem bank6_ok : Witnesses bank6 6 128 := by
  constructor
  · rfl
  · exact Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (Checked.add (yes_group6_0) yes_group6_1) yes_group6_2) yes_group6_3) yes_group6_4) yes_group6_5) yes_group6_6) yes_group6_7) yes_group6_8) yes_group6_9) yes_group6_10) yes_group6_11) yes_group6_12) yes_group6_13) yes_group6_14) yes_group6_15
  · decide +kernel

theorem at_least_6 : AtLeast 6 128 := bank6_ok.count

end Hex.Honey.Grow
