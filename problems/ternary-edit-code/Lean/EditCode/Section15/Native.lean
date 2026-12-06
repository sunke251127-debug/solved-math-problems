import EditCode.Section15.Catalogue

namespace EditCode.FixedSection.Section15.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : catalogue.all SectionCase.verify = true := by
  native_decide

theorem upper {s : SectionCase} (hs : s ∈ catalogue) {c : List Word} (hc : ValidCode c)
    (h : ∀ a ∈ s.core, a ∈ c) : c.length ≤ 35 :=
  upper_of_checked_catalogue checked hs hc h

end EditCode.FixedSection.Section15.Native
