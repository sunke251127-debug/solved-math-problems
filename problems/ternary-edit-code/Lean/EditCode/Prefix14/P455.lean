import EditCode.Prefix14.Symmetry
import EditCode.FastPrefix

namespace EditCode.PackedSections.Fourteen

/-- Secondary counts (4, 5, 5); the other first symbols must supply 22 words. -/
private theorem checked : FastPrefix.check 4 5 5 22 = true := by native_decide

theorem p455 : Impossible 4 5 5 :=
  fun hc ha hb hd hr => FastPrefix.excludes checked hc ha hb hd hr

end EditCode.PackedSections.Fourteen
