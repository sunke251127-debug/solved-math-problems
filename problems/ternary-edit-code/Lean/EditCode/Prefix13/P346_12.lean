import EditCode.SplitThirteenShards

namespace EditCode.SplitSections.Native
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem p346_12 : shard 3 4 6 12 = true := by native_decide

end EditCode.SplitSections.Native
