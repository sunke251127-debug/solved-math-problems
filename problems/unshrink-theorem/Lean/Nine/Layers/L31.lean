import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-31.txt"

theorem core31 : CoreCase 31 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
