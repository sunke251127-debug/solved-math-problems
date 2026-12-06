import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-36.txt"

theorem core36 : CoreCase 36 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
