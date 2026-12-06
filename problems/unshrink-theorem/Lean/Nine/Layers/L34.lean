import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-34.txt"

theorem core34 : CoreCase 34 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
