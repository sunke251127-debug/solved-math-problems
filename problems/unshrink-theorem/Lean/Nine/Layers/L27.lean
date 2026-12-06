import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-27.txt"

theorem core27 : CoreCase 27 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
