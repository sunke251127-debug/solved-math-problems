import EditCode.Double13Catalogue
import EditCode.Double13Filter
import EditCode.Mixed36

namespace EditCode.Double13.Native

/-- The two full five-tail catalogues jointly leave fewer than ten compatible words
in the third six-letter prefix class. -/
theorem checked : check catalogue catalogue 20 10 = true := by native_decide

theorem excluded {c : List Word} (hc : ValidCode c)
    (left : symbolCount c firstSymbol 0 = 13) (right : symbolCount c firstSymbol 1 = 13)
    (low : 10 ≤ symbolCount c firstSymbol 2) : False :=
  check_sound cover cover checked hc left right low

theorem doubleBlocked : SplitSections.DoubleBlocked :=
  fun hc left right low => excluded hc left right (by omega)

end EditCode.Double13.Native