import EditCode.SplitThirteenShards

namespace EditCode.SplitSections.Native
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem p256_12 : shard 2 5 6 12 = true := by native_decide

end EditCode.SplitSections.Native
