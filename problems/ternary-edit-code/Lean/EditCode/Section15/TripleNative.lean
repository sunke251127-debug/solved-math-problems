import EditCode.Section15.Triple
namespace EditCode.FixedSection.Section15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem tripleVerified : plans.all (fun p => triple p.s p.t p.u p.a p.b p.d) = true := by native_decide
end EditCode.FixedSection.Section15
