import EditCode.SplitThirteenShards

namespace EditCode.SplitSections.Native
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem p625_12 : shard 6 2 5 12 = true := by native_decide

end EditCode.SplitSections.Native
