import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-30.txt"

theorem core30 : CoreCase 30 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
