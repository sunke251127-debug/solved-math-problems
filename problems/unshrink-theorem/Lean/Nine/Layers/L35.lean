import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-35.txt"

theorem core35 : CoreCase 35 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
