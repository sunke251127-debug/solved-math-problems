import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-33.txt"

theorem core33 : CoreCase 33 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
