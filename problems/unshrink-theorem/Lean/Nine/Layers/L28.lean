import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-28.txt"

theorem core28 : CoreCase 28 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
