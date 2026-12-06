import EditCode.Prefix14.Symmetry
import EditCode.FastPrefix

namespace EditCode.PackedSections.Fourteen

/-- Secondary counts (6, 4, 4); the other first symbols must supply 22 words. -/
private theorem checked : FastPrefix.check 6 4 4 22 = true := by native_decide

theorem p644 : Impossible 6 4 4 :=
  fun hc ha hb hd hr => FastPrefix.excludes checked hc ha hb hd hr

end EditCode.PackedSections.Fourteen
