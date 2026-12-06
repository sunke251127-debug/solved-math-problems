import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-29.txt"

theorem core29 : CoreCase 29 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
