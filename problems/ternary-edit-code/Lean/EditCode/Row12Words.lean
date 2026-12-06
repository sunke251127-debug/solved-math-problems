import EditCode.Four

namespace EditCode.Row12Groups

def makeWord (s : Digit) (u : Four.Vertex) : Word :=
  ⟨243 + 81*s.val + u.val, by have := s.isLt; have := u.isLt; omega⟩

end EditCode.Row12Groups
