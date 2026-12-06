import Nine.Basic

namespace Nine

structure Triple where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def Triple.vals (t : Triple) : List Nat := [t.x, t.y, t.z]
def Triple.total (t : Triple) : Nat := t.x + t.y + t.z

end Nine
