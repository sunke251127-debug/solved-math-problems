import EditCode.Prefix14.P266
import EditCode.Prefix14.P365
import EditCode.Prefix14.P455
import EditCode.Prefix14.P464
import EditCode.Prefix14.P554
import EditCode.Prefix14.P563
import EditCode.Prefix14.P644
import EditCode.Prefix14.P653
import EditCode.Prefix14.P662
import EditCode.Prefix14.Complete

namespace EditCode.PackedSections.Native

/-- No first digit can have frequency fourteen in a 36-word code. -/
theorem no_fourteen_any {xs : List Word} (hc : ValidCode xs) (hn : xs.length = 36)
    (s : Digit) : symbolCount xs firstSymbol s ≠ 14 :=
  Fourteen.any_of_nine
  (Fourteen.impossible_of_check (by decide) (by decide) PackedAdj.Native.sound Fourteen.p266)
  (Fourteen.impossible_of_check (by decide) (by decide) PackedAdj.Native.sound Fourteen.p365)
  Fourteen.p455
  Fourteen.p464
  Fourteen.p554
  (Fourteen.impossible_of_check (by decide) (by decide) PackedAdj.Native.sound Fourteen.p563)
  Fourteen.p644
  (Fourteen.impossible_of_check (by decide) (by decide) PackedAdj.Native.sound Fourteen.p653)
  (Fourteen.impossible_of_check (by decide) (by decide) PackedAdj.Native.sound Fourteen.p662) hc hn s

theorem no_fourteen {xs : List Word} (hc : ValidCode xs) (hn : xs.length = 36) :
    symbolCount xs firstSymbol 0 ≠ 14 := no_fourteen_any hc hn 0

end EditCode.PackedSections.Native
