import EditCode.Section15.D0
import EditCode.Section15.D1
import EditCode.Section15.D2
import EditCode.Section15.D3
import EditCode.Section15.D4
import EditCode.Section15.D5
import EditCode.Section15.D6
import EditCode.Section15.D7

namespace EditCode.FixedSection.Section15

def catalogue : List SectionCase := D0.cases ++ D1.cases ++ D2.cases ++ D3.cases ++ D4.cases ++ D5.cases ++ D6.cases ++ D7.cases

theorem catalogue_length : catalogue.length = 78 := by decide +kernel

theorem upper_of_checked_catalogue (ok : catalogue.all SectionCase.verify = true)
    {s : SectionCase} (hs : s ∈ catalogue) {c : List Word} (hc : ValidCode c)
    (h : ∀ a ∈ s.core, a ∈ c) : c.length ≤ 35 :=
  s.upper (List.all_eq_true.mp ok s hs) hc h

end EditCode.FixedSection.Section15
