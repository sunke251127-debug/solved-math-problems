import Nine.Coverage

namespace Nine

private def evidence := include_str ".."/".."/".."/"cover-32.txt"

theorem core32 : CoreCase 32 :=
  checkLayer_sound (data := evidence) (by native_decide)

end Nine
